-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Trial
public import OAI.NumberTheory.ShaFiniteness.Assembly.Threshold

/- Modified from ShaFiniteness.Assembly.Threshold; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Terminal

variable {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)]

/-- Proxy test cost on a pair of masks. `c₀`, `c` are crossing costs;
`s` is added to each as slack. `D` is summed discrepancy in reduction,
`a` is the size of the event. `g` here is the degree of the field. -/
def proxyV (u : ParamV) (s g a c₀ c D : ℝ) :=
  (2 * g * ((c₀ + s) + (c + s)) + D) / (a * u.P)

lemma proxy_smallV (hi : volume.real I ≤ 1e21)
    {u : ParamV} {s g a : ℝ} (hs : 0 < s) (hg : 0 < g) (ha : 0 < a)
    (hga : g ≤ a * (2 * u.P / u.X ^ 60))
    {c₀ c D : ℝ → ℝ} (h₀ : SmallIntegral I c₀ (u.X ^ 52 * s))
    (hc : SmallIntegral I c (u.X ^ 52 * s))
    (hd : SmallIntegral I D (a * (s * u.P / (u.Y : ℝ) ^ 20))) :
    SmallIntegral I (fun t => proxyV u s g a (c₀ t) (c t) (D t)) (s / (u.Y : ℝ) ^ 15) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q1 := @IsTopologicalRing.toIsSemitopologicalRing _ _ _ instIsTopologicalRingReal
   have q2 := @IsSemitopologicalRing.toIsSemitopologicalSemiring _ _ _ q1
   have q3 := @IsSemitopologicalSemiring.toContinuousAdd _ _ _ q2
   have q4 := @integrable_const _ ℝ _ _ Real.normedAddCommGroup qi1 s
   have q5 := @Integrable.add _ _ _ _ _ _ q3 _ _ (IntegrableOn.integrable (@And.left _ _ h₀)) q4
   have q6 := @Integrable.add _ _ _ _ _ _ q3 _ _ (IntegrableOn.integrable (@And.left _ _ hc)) q4
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q8 := Integrable.const_mul (@Integrable.add _ _ _ _ _ _ q3 _ _ q5 q6) (2 * g)
   have q9 := @Integrable.add _ _ _ _ _ _ q3 _ _ q8 (@And.left _ _ hd)
   let q10 : ℝ := Nat.cast u.Y
   let q11 := q10 ^ 15
   let q12 := Measure.restrict volume I
   have q13 := @integral_div ℝ Real.measureSpace.toMeasurableSpace q12 ℝ Real.instRCLike (a * ParamV.P u) (fun t => 2 * g * (c₀ t + s + (c t + s)) + D t)
   have q14 := @congrArg _ Prop _ _ (fun _a => _a ≤ s / q11) q13
   have q15 := @congrArg _ Prop _ _ (fun _a => _a / (a * ParamV.P u) ≤ s / q11) (@integral_add ℝ ℝ _ _ _ q12 _ D q8 (@And.left _ _ hd))
   let q16 := ∫ (a : ℝ), D a ∂q12
   have q17 := @integral_const_mul ℝ Real.measureSpace.toMeasurableSpace q12 ℝ Real.instRCLike (2 * g) (fun a => c₀ a + s + (c a + s))
   have q18 := @congrArg _ Prop _ _ (fun _a => (_a + q16) / (a * ParamV.P u) ≤ s / q11) q17
   have q19 := @congrArg _ Prop _ _ (fun _a => (2 * g * _a + q16) / (a * ParamV.P u) ≤ s / q11) (integral_add q5 q6)
   have q20 := @congrArg _ Prop _ _ (fun _a => (2 * g * (_a + ∫ (a : ℝ), c a + s ∂q12) + q16) / (a * ParamV.P u) ≤ s / q11) (integral_add (@And.left _ _ h₀) q4)
   let q21 := ∫ (a : ℝ), c₀ a ∂q12
   have q22 := @congrArg _ Prop _ _ (fun _a => (2 * g * (q21 + ∫ (a : ℝ), s ∂q12 + _a) + q16) / (a * ParamV.P u) ≤ s / q11) (integral_add (@And.left _ _ hc) q4)
   have q23 := @setIntegral_const ℝ _ Real.measureSpace.toMeasurableSpace _ _ I volume Real.instCompleteSpace s
   let q24 := ∫ (a : ℝ), c a ∂q12
   have q25 := @congrArg _ Prop _ _ (fun _a => (2 * g * (q21 + _a + (q24 + _a)) + q16) / (a * ParamV.P u) ≤ s / q11) q23
   let q26 := Measure.real volume I
   have q27 := @congrArg _ Prop _ _ (fun _a => (2 * g * (q21 + _a + (q24 + _a)) + q16) / (a * ParamV.P u) ≤ s / q11) (@smul_eq_mul ℝ Real.instMul q26 s)
   let q29 : ℝ := Nat.cast (Param.r u.base)
   let q30 := Real.log q29
   let q31 := HeckeWeil.Money.scale 144926967858950887141055249124373539336990228478935244800000000000000000000000000000000000000000000000000000144926967858950887141055249124373539336990228480 1 + HeckeWeil.Money.scale 425902080 q30
   let q32 := q31 + (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118566400000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q33 := Real.log q10
   let q34 := q10 ^ 15
   let q35 := q34⁻¹
   let q36 := Real.log q35
   let q37 := HeckeWeil.Money.scale 7098368 q36
   let q38 := HeckeWeil.Money.scale 14492696785895088714105524912437353933699022848000000000 q33 + q37
   let q39 := Real.log q34
   have q40 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981658417600290511037896825470886265353983286463169
     (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 7098368 q39)
   have q41 := HeckeWeil.Money.payRight _ _ _ q32 _ (HeckeWeil.Money.payLeft _ _ _ q38 _ q40)
   let q42 := Real.log (q35 * s)
   let q43 := HeckeWeil.Money.scale 7098368 q42
   let q44 := q43 + HeckeWeil.Money.scale 7098368 (Real.log s)
   let q45 := ParamV.P u * a
   let q46 := Real.log q45
   let q47 := Real.log q45⁻¹
   let q48 := HeckeWeil.Money.scale 7098368 q46 + HeckeWeil.Money.scale 7098368 q47
   let q49 := q44 + q48
   let q50 := s * q26
   let q51 := Real.log q26
   let q52 := HeckeWeil.Money.scale 7098368 (Real.log q50) + HeckeWeil.Money.scale 7098368 q51
   let q53 := q21 + q50
   let q54 := q24 + q50
   let q55 := q53 + q54
   let q56 := q55 * g
   let q57 := Real.log q56
   let q58 := HeckeWeil.Money.scale 7098368 q57
   let q59 := Real.log q55
   let q60 := q58 + (HeckeWeil.Money.scale 7098368 q59 + HeckeWeil.Money.scale 7098368 (Real.log g))
   let q61 := q52 + q60
   let q62 := q49 + q61
   let q63 := HeckeWeil.Money.NormLemma.qp 1 0 * q56
   let q64 := Real.log q63
   let q65 := HeckeWeil.Money.scale 7098368 q64
   let q66 := q63 + q16
   let q67 := q45⁻¹ * q66
   let q68 := Real.log q67
   let q69 := HeckeWeil.Money.scale 7098368 q68
   let q70 := q65 + q69
   let q71 := Real.log q66
   let q72 := HeckeWeil.Money.scale 7098368 q71
   let q73 := q29 ^ 60
   let q74 := Real.log q73
   let q75 := HeckeWeil.Money.scale 7098368 q74
   let q76 := q72 + q75
   let q77 := q70 + q76
   let q78 := q73⁻¹
   let q79 := Real.log q78
   let q80 := q78 * q45
   let q81 := Real.log q80
   let q82 := HeckeWeil.Money.scale 7098368 q81
   let q83 := HeckeWeil.Money.scale 7098368 q79 + q82
   let q84 := HeckeWeil.Money.NormLemma.qp 1 0 * q80
   let q85 := Real.log q84
   let q86 := HeckeWeil.Money.scale 7098368 q85
   let q87 := Real.log q30
   let q88 := HeckeWeil.Money.scale 144926967858950887141055249124373539336990228480 q87
   let q89 : ℝ := Nat.cast u.base.t
   let q90 := Real.log (q89 ^ HeckeWeil.Money.NormLemma.qp 0 99999999)
   let q91 := HeckeWeil.Money.scale 14492696785895088714105524912437353933699022848000000000 q90
   let q92 := q86 + (q88 + q91)
   let q93 := q83 + q92
   let q94 := q77 + q93
   let q95 := Real.log q89
   let q96 := HeckeWeil.Money.scale 144926967858950887141055249124373539336990228480 q95
   let q97 := q96 + HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q98 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q89
   let q99 := Real.log q98
   let q100 := HeckeWeil.Money.scale 144926967858950887141055249124373539336990228480 q99
   let q101 := HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981658417600290511037896825470886265353983286463169 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q100
   let q102 := q97 + q101
   let q103 := q102 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   let q104 := q94 + q103
   have q105 := HeckeWeil.Money.payLeft _ _ _ q104 _ (HeckeWeil.Money.payLeft _ _ _ q62 _ q41)
   let q106 := HeckeWeil.Money.scale 0 q39
   let q107 := HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981658417600290511037896825470886265353983286463169 (Real.log 1) + q106
   have q108 := HeckeWeil.Money.payRight _ _ _ q107 _ (@HeckeWeil.Money.payLeft 106475520 _ _ q37 q33 (@HeckeWeil.Money.payLeaf 14492696785895088714105524912437353933699022848000000000 106475520 q33))
   have q109 := HeckeWeil.Money.payLeft _ _ _ q62 _ (HeckeWeil.Money.payRight _ _ _ q32 _ q108)
   let q110 := HeckeWeil.Money.scale 14492696785895088714105524912437353933699022848106475520 q33
   let q111 := q110 + q37
   have q112 := HeckeWeil.Money.payScale 7098368 15 (q32 + (q107 + q38) + q62 + q104) (q32 + (q107 + q111) + q62 + q104) q33 (HeckeWeil.Money.payLeft _ _ _ q104 _ q109)
   have q113 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q10 15)
   have q114 := HeckeWeil.Money.payLeft _ _ _ q104 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q62 q39 (@HeckeWeil.Money.payRight 7098368 _ _ q32 q39 (@HeckeWeil.Money.payLeft 7098368 q107 _ q111 q39 q40)))
   let q115 := HeckeWeil.Money.scale 7098368 q39
   let q116 := HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981658417600290511037896825470886265353983286463169 (Real.log 1) + q115
   have q117 := HeckeWeil.Money.payRight _ _ _ q116 _ (@HeckeWeil.Money.payRight 7098368 q37 _ q110 q36 (@HeckeWeil.Money.payLeaf 7098368 7098368 q36))
   have q118 := HeckeWeil.Money.payLeft _ _ _ q62 _ (HeckeWeil.Money.payRight _ _ _ q32 _ q117)
   have q119 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q114) (HeckeWeil.Money.payLeft _ _ _ q104 _ q118) (HeckeWeil.Money.flipEq _ _ (Real.log_inv q34))
   have q120 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q105 q112 q113) q119
   have q121 := HeckeWeil.Money.payLeft _ _ _ q61 _ (@HeckeWeil.Money.payRight 7098368 _ q48 q44 q47 (@HeckeWeil.Money.payRight 7098368 _ _ _ q47 (@HeckeWeil.Money.payLeaf 0 7098368 q47)))
   let q122 := q110 + HeckeWeil.Money.scale 14196736 q36
   let q123 := q116 + q122
   let q124 := q32 + q123
   have q125 := HeckeWeil.Money.payLeft _ _ _ q104 _ (HeckeWeil.Money.payRight _ _ _ q124 _ q121)
   let q126 := HeckeWeil.Money.scale 0 q47
   have q127 := HeckeWeil.Money.payLeft _ _ _ q126 _ (HeckeWeil.Money.payLeaf 0 7098368 q46)
   have q128 := HeckeWeil.Money.payLeft _ _ _ q61 _ (HeckeWeil.Money.payRight _ _ _ q44 _ q127)
   have q129 := HeckeWeil.Money.payLeft _ _ _ q104 _ (HeckeWeil.Money.payRight _ _ _ q124 _ q128)
   have q130 := HeckeWeil.Money.payLe _ _ _ _ _ _ q125 (HeckeWeil.Money.payNeg _ _ _ _ q129) (HeckeWeil.Money.weakenEq _ _ (Real.log_inv q45))
   have q131 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 144926967858950887141055249124373539336990228478935244800000000000000000000000000000000000000000000000000000144926967858950887141055249124373539336990228480 1) _
     (HeckeWeil.Money.payLeaf 0 425902080 q30)
   have q132 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118566400000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q131
   let q133 := HeckeWeil.Money.scale 0 q46
   let q134 := q44 + (q133 + q126) + q61
   have q135 := HeckeWeil.Money.payLeft _ _ _ q134 _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q132)
   let q136 := HeckeWeil.Money.scale 0 q30
   let q137 := HeckeWeil.Money.scale 144926967858950887141055249124373539336990228478935244800000000000000000000000000000000000000000000000000000144926967858950887141055249124373539336990228480 1 + q136
   let q138 := q137 + (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118566400000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q123 + q134
   have q139 := HeckeWeil.Money.payScale 7098368 60 (q138 + q104) (q124 + q134 + q104) q30 (HeckeWeil.Money.payLeft _ _ _ q104 _ q135)
   have q140 := HeckeWeil.Money.payLeft _ _ _ q93 _ (@HeckeWeil.Money.payRight 7098368 q76 _ q70 q74 (@HeckeWeil.Money.payRight 7098368 q75 _ q72 q74 (@HeckeWeil.Money.payLeaf 7098368 7098368 q74)))
   have q141 := HeckeWeil.Money.payRight _ _ _ q138 _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q140)
   have q142 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q29 60)
   have q143 := HeckeWeil.Money.stepLL _ _ _ q130 (HeckeWeil.Money.payLe _ _ _ _ _ _ q139 q141 q142)
   have q144 := HeckeWeil.Money.payRight _ _ _ (q70 + (q72 + HeckeWeil.Money.scale 14196736 q74)) _ (@HeckeWeil.Money.payLeft 7098368 _ q83 q92 q79 (@HeckeWeil.Money.payLeft 7098368 _ _ q82 q79 (@HeckeWeil.Money.payLeaf 0 7098368 q79)))
   have q145 := HeckeWeil.Money.payRight _ _ _ q138 _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q144)
   let q146 := HeckeWeil.Money.scale 0 q79
   let q147 := q146 + q82
   let q148 := q147 + q92
   have q149 := HeckeWeil.Money.payLeft _ _ _ q148 _ (@HeckeWeil.Money.payRight 7098368 q76 _ q70 q74 (@HeckeWeil.Money.payRight 7098368 q75 _ q72 q74 (@HeckeWeil.Money.payLeaf 7098368 7098368 q74)))
   have q150 := HeckeWeil.Money.payRight _ _ _ q138 _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q149)
   have q151 := HeckeWeil.Money.payLe _ _ _ _ _ _ q145 (HeckeWeil.Money.payNeg _ _ _ _ q150) (@HeckeWeil.Money.weakenEq q79 _ (@Real.log_inv q73))
   have q152 := HeckeWeil.Money.payLeaf 144926967858950887141055249124373539336990228480 144926967858950887141055249124373539336990228478935244800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q153 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118566400000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q136 _ q152)
   have q154 := HeckeWeil.Money.payLeft _ _ _ q134 _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q153)
   let q155 := q77 + q148
   let q156 := q155 + q103
   let q157 := HeckeWeil.Money.scale 144926967858950887141055249124373539336990228480 1 + q136
   let q158 := q157 + (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118566400000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q159 := q158 + q123 + q134
   let q160 := q159 + q156
   have q161 := HeckeWeil.Money.payScale 14492696785895088714105524912437353933699022847893524480 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q160 (q138 + q156) 1
     (HeckeWeil.Money.payLeft _ _ _ q156 _ q154)
   have q162 := HeckeWeil.Money.payLeaf 14492696785895088714105524912437353933699022847893524480 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q163 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118566400000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q162
   have q164 := HeckeWeil.Money.payLeft _ _ _ q123 _ (HeckeWeil.Money.payRight _ _ _ q157 _ q163)
   have q165 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q134 _ q164)
   have q166 := HeckeWeil.Money.payScale 14492696785895088714105524912437353933699022847893524480 1 q160 (q157 + (HeckeWeil.Money.scale 28985393571790177428211049824874707867398045695787048960
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118566400000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q123 + q134 + q156) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q165
   have q167 := HeckeWeil.Money.payLe _ _ _ _ _ _ q161 q166 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q168 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ (@HeckeWeil.Money.payLeft 14492696785895088714105524912437353933699022847893524480 q97 _ q101 _
     (@HeckeWeil.Money.payRight 14492696785895088714105524912437353933699022847893524480 _ _ q96 _
     (@HeckeWeil.Money.payLeaf 14492696785895088714105524912437353933699022847893524480 14492696785895088714105524912437353933699022847893524480 _)))
   have q169 := HeckeWeil.Money.payRight _ _ _ q159 _ (HeckeWeil.Money.payRight _ _ _ q155 _ q168)
   have q170 := HeckeWeil.Money.payLe _ _ _ _ _ _ q165 q169 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have q171 := HeckeWeil.Money.payRight _ _ _ q158 _ (@HeckeWeil.Money.payLeft 144926967858950887141055249124373539336961835008 q116 _ q122 _ (@HeckeWeil.Money.payLeft 144926967858950887141055249124373539336961835008 _ _ q115 _
     (@HeckeWeil.Money.payLeaf 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981658417600290511037896825470886265353983286463169 144926967858950887141055249124373539336961835008 _)))
   let q172 := q96 + HeckeWeil.Money.scale 28985393571790177428211049824874707867398045695787048960 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q173 := q172 + q101
   have q174 := HeckeWeil.Money.payLeft _ _ _ (q155 + (q173 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) _ (HeckeWeil.Money.payLeft _ _ _ q134 _ q171)
   have q175 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 144926967858950887141055249124373539336961835008 _) q174 (HeckeWeil.Money.flipEq _ _ Real.log_one)
   have q176 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q151 q167) (HeckeWeil.Money.stepLL _ _ _ q170 q175)
   have q177 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q120 q143) q176
   have q178 := HeckeWeil.Money.payLeaf 0 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))
   have q179 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ q178
   have q180 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q179
   have q181 := HeckeWeil.Money.payRight _ _ _ q155 _ (HeckeWeil.Money.payRight _ _ _ q173 _ q180)
   let q182 := HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981803344568149461925037880720010638893320248298177 (Real.log 1) + q115 + q122
   let q183 := q158 + q182 + q134
   have q184 := HeckeWeil.Money.payLeaf 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118566400000 149065728 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q185 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q184
   have q186 := HeckeWeil.Money.payLeft _ _ _ q182 _ (HeckeWeil.Money.payRight _ _ _ q157 _ q185)
   let q187 := q155 + (q173 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))
   have q188 := HeckeWeil.Money.payLeft _ _ _ q187 _ (HeckeWeil.Money.payLeft _ _ _ q134 _ q186)
   let q189 := q157 + (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118715465728
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q190 := q189 + q182 + q134
   let q191 := q190 + q187
   have q192 := HeckeWeil.Money.payScale 7098368 21 (q183 + q187) q191 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q188
   have q193 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))
   have q194 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))) _ q193
   have q195 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q194
   have q196 := HeckeWeil.Money.payRight _ _ _ q155 _ (HeckeWeil.Money.payRight _ _ _ q173 _ q195)
   have q197 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q192 (HeckeWeil.Money.payRight _ _ _ q190 _ q196)
   have q198 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q183 _ q181) q197 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 999999999999999999999 1 21 476837158203124 rfl))
   have q199 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))
   have q200 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q199
   have q201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ q200
   have q202 := HeckeWeil.Money.payRight _ _ _ q155 _ (HeckeWeil.Money.payRight _ _ _ q173 _ q201)
   have q203 := HeckeWeil.Money.payScale 7098368 1 q191 (q190 + (q155 + (q173 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) (HeckeWeil.Money.payRight _ _ _ q190 _ q202)
   have q204 := HeckeWeil.Money.payLeaf 28393472 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
   have q205 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q204
   have q206 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q205
   have q207 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ q206
   have q208 := HeckeWeil.Money.payRight _ _ _ q155 _ (HeckeWeil.Money.payRight _ _ _ q173 _ q207)
   have q209 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q203 (HeckeWeil.Money.payRight _ _ _ q190 _ q208)
   have q210 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q190 _ q196) q209 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 476837158203124 152587890624 1 3124 rfl))
   have q211 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q199
   have q212 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ q211
   have q213 := HeckeWeil.Money.payRight _ _ _ q155 _ (HeckeWeil.Money.payRight _ _ _ q173 _ q212)
   have q214 := HeckeWeil.Money.payLeaf 35491840 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
   have q215 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q214
   have q216 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q215
   have q217 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ q216
   have q218 := HeckeWeil.Money.payRight _ _ _ q155 _ (HeckeWeil.Money.payRight _ _ _ q173 _ q217)
   have q219 := HeckeWeil.Money.payScale 7098368 3 (q190 + (q155 + (q173 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 35491840 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))))) (q190 + (q155 + (q173 + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 56786944 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))))) (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) (HeckeWeil.Money.payRight _ _ _ q190 _ q218)
   have q220 := HeckeWeil.Money.payLeaf 149065728 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q221 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 56786944 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ q220
   have q222 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q221
   have q223 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ q222
   have q224 := HeckeWeil.Money.payRight _ _ _ q155 _ (HeckeWeil.Money.payRight _ _ _ q173 _ q223)
   have q225 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q219 (HeckeWeil.Money.payRight _ _ _ q190 _ q224)
   have q226 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q190 _ q213) q225 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 152587890624 3124 3 4 rfl))
   have q227 := HeckeWeil.Money.payLeaf 28393472 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
   have q228 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 156164096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q227
   have q229 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q228
   have q230 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ q229
   have q231 := HeckeWeil.Money.payRight _ _ _ q155 _ (HeckeWeil.Money.payRight _ _ _ q173 _ q230)
   have q232 := HeckeWeil.Money.payLeaf 156164096 141967360 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q233 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ q232
   have q234 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q233
   have q235 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ q234
   have q236 := HeckeWeil.Money.payRight _ _ _ q155 _ (HeckeWeil.Money.payRight _ _ _ q173 _ q235)
   let q237 := q173 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368
     (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   let q238 := q155 + q237
   have q239 := HeckeWeil.Money.payScale 28393472 5 (q190 + (q155 + (q173 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 156164096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))))) (q190 + q238) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q190 _ q236)
   have q240 := HeckeWeil.Money.payLeaf 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981803344568149461925037880720010638893320248298177 28393472 (Real.log 1)
   have q241 := HeckeWeil.Money.payLeft _ _ _ q122 _ (HeckeWeil.Money.payLeft _ _ _ q115 _ q240)
   have q242 := HeckeWeil.Money.payLeft _ _ _ q134 _ (HeckeWeil.Money.payRight _ _ _ q189 _ q241)
   have q243 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q239 (HeckeWeil.Money.payLeft _ _ _ q238 _ q242)
   have q244 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q190 _ q231) q243 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3124 4 5 0 rfl))
   have q245 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q198 q210) (HeckeWeil.Money.stepLL _ _ _ q226 q244)
   have q246 := HeckeWeil.Money.payRight _ _ _ q147 _ (@HeckeWeil.Money.payRight 14492696785895088714105524912437353933699022848000000000 _ _ q86 q90
     (@HeckeWeil.Money.payRight 14492696785895088714105524912437353933699022848000000000 _ q91 q88 q90 (@HeckeWeil.Money.payLeaf 0 14492696785895088714105524912437353933699022848000000000 q90)))
   have q247 := HeckeWeil.Money.payLeft _ _ _ q237 _ (HeckeWeil.Money.payRight _ _ _ q77 _ q246)
   let q248 := HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981803344568149461925037880720010638893320276691649 (Real.log 1) + q115
   let q249 := q248 + q122
   let q250 := q189 + q249 + q134
   let q251 := HeckeWeil.Money.scale 0 q90
   let q252 := q88 + q251
   let q253 := q86 + q252
   let q254 := q77 + (q147 + q253)
   let q255 := q250 + (q254 + q237)
   have q256 := HeckeWeil.Money.payScale 144926967858950887141055249124373539336990228480 100000000 q255 (q250 + q238) q90 (HeckeWeil.Money.payRight _ _ _ q250 _ q247)
   have q257 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ (@HeckeWeil.Money.payLeft 144926967858950887141055249124373539336990228480 q172 _ q101 q95
     (@HeckeWeil.Money.payLeft 144926967858950887141055249124373539336990228480 q96 _ _ q95 (@HeckeWeil.Money.payLeaf 144926967858950887141055249124373539336990228480 144926967858950887141055249124373539336990228480 q95)))
   have q258 := HeckeWeil.Money.payRight _ _ _ q250 _ (HeckeWeil.Money.payRight _ _ _ q254 _ q257)
   let q259 := HeckeWeil.Money.scale 289853935717901774282110498248747078673980456960 q95 + HeckeWeil.Money.scale 28985393571790177428211049824874707867398045695787048960 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q101 + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   have q260 := HeckeWeil.Money.payScale 144926967858950887141055249124373539336990228480 1 q255 (q250 + (q254 + q259)) q95 q258
   have q261 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q89)
   have q262 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 99999999 q261)
   have q263 := HeckeWeil.Money.payRight _ _ _ q77 _ (@HeckeWeil.Money.payRight 7098368 _ q253 q147 q85 (@HeckeWeil.Money.payLeft 7098368 _ q86 q252 q85 (@HeckeWeil.Money.payLeaf 0 7098368 q85)))
   have q264 := HeckeWeil.Money.payRight _ _ _ q250 _ (HeckeWeil.Money.payLeft _ _ _ q259 _ q263)
   have q265 := HeckeWeil.Money.payLeaf 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118715465728 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q266 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q265
   have q267 := HeckeWeil.Money.payLeft _ _ _ q249 _ (HeckeWeil.Money.payRight _ _ _ q157 _ q266)
   let q268 := HeckeWeil.Money.scale 0 q85
   let q269 := q268 + q252
   have q270 := HeckeWeil.Money.payLeft _ _ _ (q77 + (q147 + q269) + q259) _ (HeckeWeil.Money.payLeft _ _ _ q134 _ q267)
   have q271 := HeckeWeil.Money.payRight _ _ _ q77 _ (@HeckeWeil.Money.payLeft 7098368 q147 _ q269 q81 (@HeckeWeil.Money.payRight 7098368 q82 _ q146 q81 (@HeckeWeil.Money.payLeaf 7098368 7098368 q81)))
   let q272 := q157 + (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118722564096
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q273 := q272 + q249
   let q274 := q273 + q134
   have q275 := HeckeWeil.Money.payRight _ _ _ q274 _ (HeckeWeil.Money.payLeft _ _ _ q259 _ q271)
   have q276 := HeckeWeil.Money.Translate.rdiv (2 * ParamV.P u) (ParamV.X u ^ 60 :)
   have q277 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have q278 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q29 (Nat.cast (OfNat.ofNat (nat_lit 60)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 60) (@HeckeWeil.Money.NormLemma.tr _ _ q73
     (@HeckeWeil.Money.NormLemma.co₂ _ q29 q29 _ _ (@HeckeWeil.Money.NormLemma.rr q29) (@HeckeWeil.Money.NormLemma.qp_nat 59)) (@HeckeWeil.Money.NormLemma.rpnat q29 59))
   have q279 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q277 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q278)
   have q280 := HeckeWeil.Money.NormLemma.tr _ _ _ q279 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ q78) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm _ q78)))
   have q281 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr a) (HeckeWeil.Money.NormLemma.tr _ _ _ q276 q280)
   have q282 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm a _) (@HeckeWeil.Money.NormLemma.tr _ _ q84 (@HeckeWeil.Money.NormLemma.tiass _ _ a) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q80
     (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.tiass q78 _ a)))
   have q283 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr g) (HeckeWeil.Money.NormLemma.tr _ _ _ q281 q282)
   have q284 := HeckeWeil.Money.stepTL _ _ _ hg (HeckeWeil.Money.Translate.yes _ _ q283 hga)
   have q285 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q284)
   have q286 := HeckeWeil.Money.payLe _ _ _ _ _ _ q264 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q270 q275) q285
   have q287 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q256 q260 q262) q286
   have q288 := HeckeWeil.Money.payLeft _ _ _ q269 _ (@HeckeWeil.Money.payLeft 7098368 q146 _ q82 q79 (@HeckeWeil.Money.payLeaf 0 7098368 q79))
   have q289 := HeckeWeil.Money.payLeft _ _ _ q259 _ (HeckeWeil.Money.payRight _ _ _ q77 _ q288)
   have q290 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q274 _ q289) (@HeckeWeil.Money.payLeft 7098368 q274 _ _ q46 (@HeckeWeil.Money.payRight 7098368 q134 _ q273 q46 q128))
   have q295 := fun (q291 : 0 < q84) => have q294 := (fun (q292 : q80 ≤ 0) => have q293 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q80) q292 :); (HeckeWeil.Money.absurdLe _ _ q293 q291 :) :);
     (HeckeWeil.Money.refuteLe _ _ q294 :)
   have q296 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q295 q284)
   have q297 := HeckeWeil.Money.payLe _ _ _ _ _ _ q275 q290 (HeckeWeil.Money.weakenEq _ _ q296)
   let q298 := q83 + q269
   have q299 := HeckeWeil.Money.payLeft _ _ _ q298 _ (@HeckeWeil.Money.payLeft 7098368 _ q70 q76 q68 (@HeckeWeil.Money.payRight 7098368 _ q69 q65 q68 (@HeckeWeil.Money.payLeaf 0 7098368 q68)))
   have q300 := HeckeWeil.Money.payRight _ _ _ (q273 + (q44 + (HeckeWeil.Money.scale 7098368 q46 + q126) + q61)) _ (HeckeWeil.Money.payLeft _ _ _ q259 _ q299)
   let q301 := HeckeWeil.Money.scale 0 q68
   have q302 := HeckeWeil.Money.payRight _ _ _ (q65 + q301) _ (@HeckeWeil.Money.payLeft 7098368 q72 _ q75 q71 (@HeckeWeil.Money.payLeaf 7098368 7098368 q71))
   have q303 := HeckeWeil.Money.payLeft _ _ _ q259 _ (HeckeWeil.Money.payLeft _ _ _ q298 _ q302)
   have q304 := HeckeWeil.Money.payRight _ _ _ (q273 + q62) _ q303
   have q305 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 7098368 _ _ _ q47 (@HeckeWeil.Money.payRight 7098368 _ q62 q273 q47 q121)) q304
   have q306 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q10)
   have q307 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame q10 7) q306
   have q308 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q34) q307
   have q309 := HeckeWeil.Money.DB.mulNN _ _ q308 (HeckeWeil.Money.relax _ _ hs)
   have q310 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr g)
   have q311 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr q21) (HeckeWeil.Money.NormLemma.ticomm q26 s)
   have q312 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr q24) (HeckeWeil.Money.NormLemma.ticomm q26 s)
   have q313 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q311 q312
   have q314 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q310 q313
   have q315 := HeckeWeil.Money.NormLemma.tr _ _ _ q314 (@HeckeWeil.Money.NormLemma.tr _ _ q63 (@HeckeWeil.Money.NormLemma.tiass _ g q55) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q56 (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm g q55)))
   have q316 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q315 (HeckeWeil.Money.NormLemma.rr q16)
   have q317 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.ticomm a (ParamV.P u))
   have q318 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q316 q317
   have q319 := HeckeWeil.Money.NormLemma.tr _ _ _ q318 (HeckeWeil.Money.NormLemma.ticomm q66 (q45⁻¹))
   have q320 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) q319
   have q321 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q10) (HeckeWeil.Money.NormLemma.qp_nat 14)
   have q322 := HeckeWeil.Money.NormLemma.tr _ _ _ q321 (HeckeWeil.Money.NormLemma.rpnat q10 14)
   have q323 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q10 15) q322
   have q324 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q323)
   have q325 := HeckeWeil.Money.NormLemma.tr _ _ _ q324 (HeckeWeil.Money.NormLemma.ticomm s q35)
   have q326 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv s q11) q325
   have q330 := HeckeWeil.Money.payRight _ _ _ q248 _ (@HeckeWeil.Money.payRight 7098368 q37 _ q110 q36 (@HeckeWeil.Money.payLeaf 7098368 7098368 q36))
   have q331 := HeckeWeil.Money.payLeft _ _ _ (q43 + HeckeWeil.Money.scale 0 (Real.log s) + q48 + q61) _ (HeckeWeil.Money.payRight _ _ _ q272 _ q330)
   let q332 := HeckeWeil.Money.scale 14196736 q71 + q75
   let q333 := q65 + q301 + q332 + q298
   let q334 := q333 + q259
   have q335 := HeckeWeil.Money.payLeft _ _ _ q61 _ (@HeckeWeil.Money.payLeft 7098368 _ q44 q48 _ (@HeckeWeil.Money.payRight 7098368 _ _ q43 _ (@HeckeWeil.Money.payLeaf 0 7098368 _)))
   have q336 := HeckeWeil.Money.payLeft _ _ _ q334 _ (HeckeWeil.Money.payRight _ _ _ q273 _ q335)
   have q337 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q334 _ q331) q336
   have q338 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log s)) _ (HeckeWeil.Money.payLeaf 7098368 7098368 q42)
   have q339 := HeckeWeil.Money.payLeft _ _ _ q61 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q338)
   let q340 := q248 + q111
   let q341 := q272 + q340
   have q342 := HeckeWeil.Money.payLeft _ _ _ q334 _ (HeckeWeil.Money.payRight _ _ _ q341 _ q339)
   have q343 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q344 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q345 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q344
   have q346 := HeckeWeil.Money.NormLemma.tr _ _ _ q345 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q347 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q346
   have q348 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q347) (HeckeWeil.Money.NormLemma.rr q10)
   have q349 := HeckeWeil.Money.Translate.yes _ _ q348 (ParamV.y_big u)
   have q350 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q349
   have q351 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame q10 7) q350
   have q352 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q34) q351
   have q353 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q352 hs)
   have q354 := HeckeWeil.Money.payLe _ _ _ _ _ _ q337 q342 (HeckeWeil.Money.flipEq _ _ q353)
   have q358 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ (@HeckeWeil.Money.payRight 144926967858950887141055249124373539336990228480 _ q101 q172 _
     (@HeckeWeil.Money.payLeft 144926967858950887141055249124373539336990228480 _ _ q100 _
     (@HeckeWeil.Money.payLeaf 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981513490632431560150755770221761891814646296234689 144926967858950887141055249124373539336990228480 _)))
   let q359 := HeckeWeil.Money.scale 14196736 q42
   let q360 := q359 + HeckeWeil.Money.scale 0 (Real.log s) + q48
   let q361 := q360 + q61
   let q362 := q341 + q361
   have q363 := HeckeWeil.Money.payRight _ _ _ q362 _ (HeckeWeil.Money.payRight _ _ _ q333 _ q358)
   have q364 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q363 (@HeckeWeil.Money.payRight 144926967858950887141055249124373539336990228480 _ q334 q362 q95
     (@HeckeWeil.Money.payRight 144926967858950887141055249124373539336990228480 q237 q259 q333 q95 q257))
   have q365 := HeckeWeil.Money.payLeaf 144926967858950887141055249124373539336990228480 144926967858950887141055249124373539336990228480 q99
   have q366 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981513490632431560150755770221761891814646296234689 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q365
   have q367 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ (HeckeWeil.Money.payRight _ _ _ q172 _ q366)
   have q368 := HeckeWeil.Money.payRight _ _ _ q362 _ (HeckeWeil.Money.payRight _ _ _ q333 _ q367)
   have q377 := fun (q369 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q370 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q372 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q369 :); have q373 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q370 :); have q376 := (fun (q371 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q374 := (HeckeWeil.Money.stepTL _ _ _ q373 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q371) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q372 q374) :) :);
     (HeckeWeil.Money.refuteLe _ _ q376 :)
   have q378 := HeckeWeil.Money.protectCut _ q377 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q379 := HeckeWeil.Money.DB.mulPP _ _ q378 (@HeckeWeil.Money.stepTL _ _ q89 (@Real.exp_pos _) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ q89 _ q89 (HeckeWeil.Money.NormLemma.co Real.exp _ _ q347)
     (HeckeWeil.Money.NormLemma.rr q89)) (@Param.t_big _)))
   have q380 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q379)
   have q381 := HeckeWeil.Money.payLeft _ _ _ q298 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q332 q64 (@HeckeWeil.Money.payLeft 7098368 _ q65 q301 q64 (@HeckeWeil.Money.payLeaf 0 7098368 q64)))
   let q382 := HeckeWeil.Money.scale 289853935717901774282110498248747078673980456960 q99
   let q383 := HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981513490632431560150755770221761891814646296234689 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q382
   let q384 := q172 + q383 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   have q385 := HeckeWeil.Money.payRight _ _ _ q362 _ (HeckeWeil.Money.payLeft _ _ _ q384 _ q381)
   have q386 := HeckeWeil.Money.payLeaf 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118722564096 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q387 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q386
   have q388 := HeckeWeil.Money.payLeft _ _ _ q340 _ (HeckeWeil.Money.payRight _ _ _ q157 _ q387)
   let q389 := HeckeWeil.Money.scale 0 q64
   let q390 := q389 + q301 + q332
   let q391 := q390 + q298
   let q392 := q391 + q384
   have q393 := HeckeWeil.Money.payLeft _ _ _ q392 _ (HeckeWeil.Money.payLeft _ _ _ q361 _ q388)
   have q394 := HeckeWeil.Money.payRight _ _ _ q360 _ (@HeckeWeil.Money.payRight 7098368 q60 _ q52 q57 (@HeckeWeil.Money.payLeft 7098368 q58 _ _ q57 (@HeckeWeil.Money.payLeaf 7098368 7098368 q57)))
   let q395 := q157 + (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118729662464
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q340
   have q396 := HeckeWeil.Money.payLeft _ _ _ q392 _ (HeckeWeil.Money.payRight _ _ _ q395 _ q394)
   have q402 := fun (q397 : 0 < q67) (q398 : 0 ≤ q45⁻¹) => have q401 := (fun (q399 : q66 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q398 q399) q397 :); (HeckeWeil.Money.refuteLe _ _ q401 :)
   have q403 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q29 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
     (@HeckeWeil.Money.NormLemma.co₂ _ q29 q29 _ _ (@HeckeWeil.Money.NormLemma.rr q29) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q29 99))
   have q404 := HeckeWeil.Money.Translate.r_le _ _ _ _ q403 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have q405 := HeckeWeil.Money.Translate.yes _ _ q404 (@And.left _ _ (@ParamV.P_bounds u))
   have q406 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN q29 50) q405
   have q407 := HeckeWeil.Money.DB.mulNN _ _ q406 (HeckeWeil.Money.relax _ _ ha)
   have q408 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q45) q407
   let q410 := q10 ^ 20
   let q411 := q410⁻¹
   let q412 := q411 * (ParamV.P u * (a * s))
   let q413 := HeckeWeil.Money.scale 2 q412
   let q417 := HeckeWeil.Money.scale 2 q63
   let q418 := HeckeWeil.Money.scale 2 q16
   have q419 := HeckeWeil.Money.payLeft _ _ _ q418 _ (HeckeWeil.Money.payLeaf 2 2 q63)
   have q420 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q66 + q413) _ q419
   have q421 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q63) _ (HeckeWeil.Money.payLeaf 2 2 q16)
   have q422 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q66 + q413) _ q421
   let q425 := q417 + q418
   let q426 := HeckeWeil.Money.scale 4 q412
   let q427 := HeckeWeil.Money.scale 0 q66 + q426
   have q428 := HeckeWeil.Money.payScale 1 2 (q425 + q427) (HeckeWeil.Money.scale 4 q63 + q418 + q427) q63 (@HeckeWeil.Money.payLeft 2 _ _ _ q63 q419)
   have q429 := HeckeWeil.Money.payRight _ _ _ q425 _ (@HeckeWeil.Money.payLeft 1 _ _ q426 q66 (@HeckeWeil.Money.payLeaf 0 1 q66))
   let q430 := HeckeWeil.Money.scale 1 q66
   have q431 := HeckeWeil.Money.payScale 1 2 (q425 + (q430 + q413)) (q425 + (q430 + q426)) q412 (@HeckeWeil.Money.payRight 2 _ _ q425 q412 (@HeckeWeil.Money.payRight 2 q413 q426 _ q412 (@HeckeWeil.Money.payLeaf 2 2 q412)))
   have q436 := fun (q409 : q413 < q66) (q414 : q16 ≤ q412) (q415 : q66 = q66) => have q423 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q66 (@HeckeWeil.Money.payLeft 2 _ _ q413 q66
     (@HeckeWeil.Money.payLeaf 0 2 q66))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q420 q422) (HeckeWeil.Money.weakenEq _ _ q415) :); have q424 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q422 (@HeckeWeil.Money.payRight 2 _ _ _ q412
     (@HeckeWeil.Money.payRight 2 q413 _ _ q412 (@HeckeWeil.Money.payLeaf 2 2 q412))) q414 :); have q432 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q431 (@HeckeWeil.Money.payRight 1 _ _ q425 q66 (@HeckeWeil.Money.payLeft 1 q430 _ q413 q66
     (@HeckeWeil.Money.payLeaf 1 1 q66))) q409 :); have q435 := (fun (q416 : q417 ≤ q66) => have q433 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q428 q429 q416) q432 :); have q434 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q423 q424) q433 :); (HeckeWeil.Money.crash _ q434 :) :); (HeckeWeil.Money.refuteLe _ _ q435 :)
   let q438 := Real.log q412
   let q439 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q438
   have q444 := fun (q437 : q439 < q71) (q440 : 0 < q66) => have q443 := (fun (q441 : q66 ≤ q413) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q66 q71 (HeckeWeil.Money.Bridge.right q66) _ q413 q439
     (@HeckeWeil.Money.Bridge.dyadic _ q412 q438 (@HeckeWeil.Money.Bridge.right q412) 1) q440 q441) q437 :); (HeckeWeil.Money.refuteLe _ _ q443 :)
   let q448 := Real.log q411
   let q449 := Real.log (ParamV.P u * (a * s))
   let q451 := Real.log (ParamV.P u)
   let q452 := Real.log (a * s)
   let q455 := q36 + Real.log s
   let q457 := q47 + q71
   let q465 := Real.log q410
   let q468 := -q46
   let q470 := -q39
   let q472 := HeckeWeil.Money.scale 15 q33
   let q474 := HeckeWeil.Money.scale 86650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 1733 q451
   let q475 := q474 + (HeckeWeil.Money.scale 8665
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 (Real.log 1)))
   let q476 := HeckeWeil.Money.scale 1733 q42
   let q477 := HeckeWeil.Money.scale 1733 (Real.log s) + HeckeWeil.Money.scale 1733 q46
   let q478 := q476 + q477
   let q479 := HeckeWeil.Money.scale 1733 q36
   let q480 := HeckeWeil.Money.scale 34660 q33 + q479
   have q481 := HeckeWeil.Money.payLeft _ _ _ q480 _ (HeckeWeil.Money.payLeaf 0 1733 q39)
   have q482 := HeckeWeil.Money.payRight _ _ _ q475 _ (HeckeWeil.Money.payLeft _ _ _ q478 _ q481)
   let q483 := HeckeWeil.Money.scale 1733 q47
   let q484 := HeckeWeil.Money.scale 1733 (Real.log a) + q483
   let q485 := HeckeWeil.Money.scale 1733 q68
   let q486 := HeckeWeil.Money.scale 1733 q71
   let q487 := q485 + (q486 + HeckeWeil.Money.scale 1733 q465)
   let q488 := q484 + q487
   let q489 := HeckeWeil.Money.scale 1733 q452 + HeckeWeil.Money.scale 1733 q449
   let q490 := HeckeWeil.Money.scale 1733 q448 + q489
   let q491 := HeckeWeil.Money.scale 1733 q438
   let q492 := q491 + (HeckeWeil.Money.scale 8665 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q493 := q490 + q492
   let q494 := q488 + q493
   have q495 := HeckeWeil.Money.payLeft _ _ _ q478 _ (@HeckeWeil.Money.payRight 25995 q480 _ q106 q33 (@HeckeWeil.Money.payLeft 25995 _ _ q479 q33 (@HeckeWeil.Money.payLeaf 34660 25995 q33)))
   have q496 := HeckeWeil.Money.payLeft _ _ _ q494 _ (HeckeWeil.Money.payRight _ _ _ q475 _ q495)
   have q497 := HeckeWeil.Money.payScale 1733 15 (q475 + (q106 + q480 + q478) + q494) (q475 + (q106 + (HeckeWeil.Money.scale 60655 q33 + q479) + q478) + q494) q33 q496
   have q499 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 60655 q33 + q479) _ (HeckeWeil.Money.payLeaf 0 1733 q39)
   have q500 := HeckeWeil.Money.payRight _ _ _ q475 _ (HeckeWeil.Money.payLeft _ _ _ q478 _ q499)
   have q501 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q494 _ q500)
   let q502 := HeckeWeil.Money.scale 1733 q39
   have q503 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 60655 q33) _ (HeckeWeil.Money.payLeaf 1733 1733 q36)
   have q504 := HeckeWeil.Money.payLeft _ _ _ q478 _ (HeckeWeil.Money.payRight _ _ _ q502 _ q503)
   have q505 := HeckeWeil.Money.payLeft _ _ _ q494 _ (HeckeWeil.Money.payRight _ _ _ q475 _ q504)
   have q507 := HeckeWeil.Money.payLeft _ _ _ q493 _ (@HeckeWeil.Money.payLeft 1733 _ q484 q487 q47 (@HeckeWeil.Money.payRight 1733 q126 q483 _ q47 (@HeckeWeil.Money.payLeaf 0 1733 q47)))
   let q508 := HeckeWeil.Money.scale 3466 q36
   let q509 := q502 + (HeckeWeil.Money.scale 60655 q33 + q508)
   have q510 := HeckeWeil.Money.payRight _ _ _ (q475 + (q509 + q478)) _ q507
   have q511 := HeckeWeil.Money.payRight _ _ _ q509 _ (@HeckeWeil.Money.payRight 1733 _ q477 q476 q46 (@HeckeWeil.Money.payRight 1733 q133 _ _ q46 (@HeckeWeil.Money.payLeaf 0 1733 q46)))
   let q512 := HeckeWeil.Money.scale 1733 (Real.log a) + q126
   let q513 := q512 + q487
   let q514 := q513 + q493
   have q515 := HeckeWeil.Money.payLeft _ _ _ q514 _ (HeckeWeil.Money.payRight _ _ _ q475 _ q511)
   let q517 := HeckeWeil.Money.scale 1733 (Real.log s) + q133
   let q518 := q476 + q517
   have q519 := HeckeWeil.Money.payLeft _ _ _ q518 _ (@HeckeWeil.Money.payRight 34660 _ _ q502 q33 (@HeckeWeil.Money.payLeft 34660 _ _ q508 q33 (@HeckeWeil.Money.payLeaf 25995 34660 q33)))
   have q520 := HeckeWeil.Money.payLeft _ _ _ q514 _ (HeckeWeil.Money.payRight _ _ _ q475 _ q519)
   let q521 := q502 + (HeckeWeil.Money.scale 25995 q33 + q508)
   let q522 := q521 + q518
   let q523 := q475 + q522
   have q524 := HeckeWeil.Money.payScale 1733 20 (q523 + q514) (q475 + (q509 + q518) + q514) q33 q520
   have q525 := HeckeWeil.Money.payRight _ _ _ q512 _ (@HeckeWeil.Money.payRight 1733 _ _ q485 q465 (@HeckeWeil.Money.payRight 1733 _ _ q486 q465 (@HeckeWeil.Money.payLeaf 1733 1733 q465)))
   have q526 := HeckeWeil.Money.payRight _ _ _ q523 _ (HeckeWeil.Money.payLeft _ _ _ q493 _ q525)
   have q529 := HeckeWeil.Money.payRight _ _ _ (q512 + (q485 + (q486 + HeckeWeil.Money.scale 3466 q465))) _ (@HeckeWeil.Money.payLeft 1733 _ q490 q492 q448 (@HeckeWeil.Money.payLeft 1733 _ _ q489 q448
     (@HeckeWeil.Money.payLeaf 0 1733 q448)))
   have q531 := HeckeWeil.Money.payLeaf 0 86650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q532 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733 q451) _ q531
   have q533 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8665
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 (Real.log 1))) _ q532
   let q534 := HeckeWeil.Money.scale 0 q448
   let q535 := q534 + q489
   let q536 := q513 + (q535 + q492)
   have q537 := HeckeWeil.Money.payLeft _ _ _ q536 _ (HeckeWeil.Money.payLeft _ _ _ q522 _ q533)
   let q538 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 1733 q451
   let q539 := q538 + (HeckeWeil.Money.scale 8665
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 (Real.log 1)))
   let q540 := q539 + q522
   let q541 := q540 + q536
   have q542 := HeckeWeil.Money.payScale 8665 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q541 (q523 + q536) 1 q537
   have q543 := HeckeWeil.Money.payLeaf 8665 8665 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q544 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 (Real.log 1)) _ q543
   have q545 := HeckeWeil.Money.payLeft _ _ _ q522 _ (HeckeWeil.Money.payRight _ _ _ q538 _ q544)
   have q546 := HeckeWeil.Money.payScale 8665 1 q541 (q538 + (HeckeWeil.Money.scale 17330
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 (Real.log 1))) + q522 + q536)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q536 _ q545)
   have q548 := HeckeWeil.Money.payLeaf 8665 8665 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q549 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q548
   have q550 := HeckeWeil.Money.payRight _ _ _ q535 _ (HeckeWeil.Money.payRight _ _ _ q491 _ q549)
   have q551 := HeckeWeil.Money.payRight _ _ _ q540 _ (HeckeWeil.Money.payRight _ _ _ q513 _ q550)
   let q553 := q491 + (HeckeWeil.Money.scale 17330 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   have q554 := HeckeWeil.Money.payLeft _ _ _ q553 _ (@HeckeWeil.Money.payRight 1733 _ q489 q534 q452 (@HeckeWeil.Money.payLeft 1733 _ _ _ q452 (@HeckeWeil.Money.payLeaf 0 1733 q452)))
   have q555 := HeckeWeil.Money.payRight _ _ _ q540 _ (HeckeWeil.Money.payRight _ _ _ q513 _ q554)
   let q556 := q534 + (HeckeWeil.Money.scale 0 q452 + HeckeWeil.Money.scale 1733 q449) + q553
   have q557 := HeckeWeil.Money.payLeft _ _ _ q556 _ (@HeckeWeil.Money.payLeft 1733 q512 _ q487 _ (@HeckeWeil.Money.payLeft 1733 _ _ q126 _ (@HeckeWeil.Money.payLeaf 1733 1733 _)))
   have q558 := HeckeWeil.Money.payRight _ _ _ q521 _ (@HeckeWeil.Money.payRight 1733 q517 _ q476 _ (@HeckeWeil.Money.payLeft 1733 _ _ q133 _ (@HeckeWeil.Money.payLeaf 1733 1733 _)))
   have q559 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3466 (Real.log a) + q126 + q487 + q556) _ (HeckeWeil.Money.payRight _ _ _ q539 _ q558)
   have q560 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q540 _ q557) q559
   have q562 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeaf 0 1733 q451)
   have q563 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8665
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 (Real.log 1))) _ q562
   have q564 := HeckeWeil.Money.payLeft _ _ _ (q521 + (q476 + (HeckeWeil.Money.scale 3466 (Real.log s) + q133))) _ q563
   let q565 := q513 + q556
   have q566 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q565 _ q564) (@HeckeWeil.Money.payRight 1733 q565 _ _ _ q557)
   have q567 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3466 (Real.log s)) _ (HeckeWeil.Money.payLeaf 0 1733 q46)
   have q568 := HeckeWeil.Money.payRight _ _ _ q521 _ (HeckeWeil.Money.payRight _ _ _ q476 _ q567)
   let q569 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 0 q451 + (HeckeWeil.Money.scale 8665
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 (Real.log 1)))
   have q570 := HeckeWeil.Money.payLeft _ _ _ q565 _ (HeckeWeil.Money.payRight _ _ _ q569 _ q568)
   have q574 := HeckeWeil.Money.payLeft _ _ _ q556 _ (@HeckeWeil.Money.payRight 1733 _ q487 q512 q68 (@HeckeWeil.Money.payLeft 1733 q301 q485 _ q68 (@HeckeWeil.Money.payLeaf 0 1733 q68)))
   let q575 := q569 + (q521 + (q476 + (HeckeWeil.Money.scale 3466 (Real.log s) + HeckeWeil.Money.scale 1733 q46)))
   have q576 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1733 (Real.log a)) _ (HeckeWeil.Money.payLeaf 0 1733 q47)
   have q577 := HeckeWeil.Money.payLeft _ _ _ (q301 + (q486 + HeckeWeil.Money.scale 1733 q465)) _ q576
   have q578 := HeckeWeil.Money.payRight _ _ _ q575 _ (HeckeWeil.Money.payLeft _ _ _ q556 _ q577)
   have q579 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733 q465) _ (HeckeWeil.Money.payLeaf 1733 1733 q71)
   have q580 := HeckeWeil.Money.payRight _ _ _ q484 _ (HeckeWeil.Money.payRight _ _ _ q301 _ q579)
   have q581 := HeckeWeil.Money.payRight _ _ _ q575 _ (HeckeWeil.Money.payLeft _ _ _ q556 _ q580)
   have q583 := HeckeWeil.Money.payRight _ _ _ q569 _ (@HeckeWeil.Money.payLeft 1733 _ q521 q478 q36 (@HeckeWeil.Money.payRight 1733 _ _ q502 q36 (@HeckeWeil.Money.payRight 1733 q479 q508 _ q36 (HeckeWeil.Money.payLeaf 1733 1733 q36))))
   let q584 := HeckeWeil.Money.scale 3466 q71
   let q585 := q584 + HeckeWeil.Money.scale 1733 q465
   let q586 := q484 + (q301 + q585)
   let q587 := q586 + q556
   have q588 := HeckeWeil.Money.payRight _ _ _ q521 _ (@HeckeWeil.Money.payRight 1733 q477 _ q476 _ (@HeckeWeil.Money.payLeft 1733 _ _ _ _ (@HeckeWeil.Money.payLeaf 1733 1733 _)))
   have q589 := HeckeWeil.Money.payLeft _ _ _ q587 _ (HeckeWeil.Money.payRight _ _ _ q569 _ q588)
   have q590 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q587 _ q583) q589
   have q591 := HeckeWeil.Money.payRight _ _ _ (q502 + (HeckeWeil.Money.scale 25995 q33 + q479)) _ (@HeckeWeil.Money.payLeft 1733 q476 _ q477 q42 (@HeckeWeil.Money.payLeaf 1733 1733 q42))
   have q592 := HeckeWeil.Money.payLeft _ _ _ q587 _ (HeckeWeil.Money.payRight _ _ _ q569 _ q591)
   have q594 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q452) _ (HeckeWeil.Money.payLeaf 0 1733 q449)
   have q595 := HeckeWeil.Money.payLeft _ _ _ q553 _ (HeckeWeil.Money.payRight _ _ _ q534 _ q594)
   let q596 := HeckeWeil.Money.scale 3466 q42
   let q597 := q596 + q477
   let q598 := q502 + (HeckeWeil.Money.scale 25995 q33 + q479) + q597
   have q599 := HeckeWeil.Money.payRight _ _ _ (q569 + q598) _ (HeckeWeil.Money.payRight _ _ _ q586 _ q595)
   have q600 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q449) _ (HeckeWeil.Money.payLeaf 0 1733 q452)
   have q601 := HeckeWeil.Money.payLeft _ _ _ q553 _ (HeckeWeil.Money.payRight _ _ _ q534 _ q600)
   let q602 := q539 + q598
   have q603 := HeckeWeil.Money.payRight _ _ _ q602 _ (HeckeWeil.Money.payRight _ _ _ q586 _ q601)
   have q604 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1733 _ _ _ q451 (@HeckeWeil.Money.payLeft 1733 q569 q539 q598 q451 q563)) q603
   have q606 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17330 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 1733 q438)
   have q607 := HeckeWeil.Money.payRight _ _ _ (q534 + (HeckeWeil.Money.scale 1733 q452 + HeckeWeil.Money.scale 0 q449)) _ q606
   have q608 := HeckeWeil.Money.payRight _ _ _ q602 _ (HeckeWeil.Money.payRight _ _ _ q586 _ q607)
   let q609 := HeckeWeil.Money.scale 0 q438
   let q610 := q609 + (HeckeWeil.Money.scale 17330 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   have q611 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733 q452 + HeckeWeil.Money.scale 0 q449) _ (HeckeWeil.Money.payLeaf 0 1733 q448)
   have q612 := HeckeWeil.Money.payRight _ _ _ q586 _ (HeckeWeil.Money.payLeft _ _ _ q610 _ q611)
   have q613 := HeckeWeil.Money.payRight _ _ _ q586 _ (@HeckeWeil.Money.payLeft 1733 _ q490 q610 q449 (@HeckeWeil.Money.payRight 1733 _ q489 _ q449 (@HeckeWeil.Money.payRight 1733 _ _ _ q449 (HeckeWeil.Money.payLeaf 0 1733 q449))))
   have q614 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q602 _ q612) (HeckeWeil.Money.payRight _ _ _ q602 _ q613)
   have q616 := HeckeWeil.Money.payLeaf 0 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q617 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 (Real.log 1)) _ q616
   have q618 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8665 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q617
   have q619 := HeckeWeil.Money.payLeft _ _ _ q598 _ (HeckeWeil.Money.payRight _ _ _ q538 _ q618)
   let q620 := q586 + (q490 + q610)
   let q621 := q538 + (HeckeWeil.Money.scale 8665 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 (Real.log 1))) + q598 + q620
   have q622 := HeckeWeil.Money.payScale 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q621 (q602 + q620) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q620 _ q619)
   let q623 := q474 + (HeckeWeil.Money.scale 8665 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 (Real.log 1)))
   let q624 := q623 + q598
   have q625 := HeckeWeil.Money.payScale 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q621 (q624 + q620) 1
     (@HeckeWeil.Money.payLeft 86650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q620 _
     (@HeckeWeil.Money.payLeft 86650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q598 _
     (@HeckeWeil.Money.payLeft 86650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q538 q474 _ _ q532)))
   have q628 := HeckeWeil.Money.payRight _ _ _ q624 _ (@HeckeWeil.Money.payRight 8665 _ _ q586 _ (@HeckeWeil.Money.payRight 8665 _ q610 q490 _ (@HeckeWeil.Money.payRight 8665 _ _ q609 _ q549)))
   have q629 := HeckeWeil.Money.payLeft _ _ _ q597 _ (@HeckeWeil.Money.payRight 8665 _ q480 q502 q33 (@HeckeWeil.Money.payLeft 8665 _ _ q479 q33 (@HeckeWeil.Money.payLeaf 25995 8665 q33)))
   let q630 := q490 + (q609 + (HeckeWeil.Money.scale 8665 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
   let q631 := q586 + q630
   have q632 := HeckeWeil.Money.payLeft _ _ _ q631 _ (HeckeWeil.Money.payRight _ _ _ q623 _ q629)
   have q633 := HeckeWeil.Money.payLeft _ _ _ q477 _ (HeckeWeil.Money.payLeaf 1733 1733 q42)
   have q634 := HeckeWeil.Money.payRight _ _ _ (q502 + q480) _ q633
   have q635 := HeckeWeil.Money.payLeft _ _ _ q631 _ (HeckeWeil.Money.payRight _ _ _ q623 _ q634)
   have q636 := HeckeWeil.Money.payLeft _ _ _ q630 _ (@HeckeWeil.Money.payRight 1733 _ _ q484 q68 (@HeckeWeil.Money.payLeft 1733 q301 q485 q585 q68 (@HeckeWeil.Money.payLeaf 0 1733 q68)))
   let q637 := q502 + q480 + q478
   let q638 := q623 + q637
   have q641 := HeckeWeil.Money.payLeaf 0 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q642 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8665 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q641
   have q643 := HeckeWeil.Money.payRight _ _ _ q490 _ (HeckeWeil.Money.payRight _ _ _ q609 _ q642)
   let q644 := q484 + (q485 + q585)
   have q645 := HeckeWeil.Money.payRight _ _ _ q638 _ (HeckeWeil.Money.payRight _ _ _ q644 _ q643)
   have q646 := HeckeWeil.Money.payLeaf 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267
     (Real.log 1)
   have q647 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q646
   have q648 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8665 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q647
   have q649 := HeckeWeil.Money.payLeft _ _ _ q637 _ (HeckeWeil.Money.payRight _ _ _ q474 _ q648)
   let q650 := q644 + (q490 + (q609 + (HeckeWeil.Money.scale 8665 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))))
   have q652 := HeckeWeil.Money.payLeaf 0 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q653 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 (Real.log 1)) _ q652
   have q654 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8665 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q653
   have q655 := HeckeWeil.Money.payLeft _ _ _ q637 _ (HeckeWeil.Money.payRight _ _ _ q474 _ q654)
   let q656 := q474 + (HeckeWeil.Money.scale 8665
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 (Real.log 1))) + q637
   have q657 := HeckeWeil.Money.payScale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 1 (q638 + q650) (q656 + q650) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q650 _ q655)
   have q658 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q657 (@HeckeWeil.Money.payRight 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 q650 _ q656 _
     (HeckeWeil.Money.payRight _ _ _ q644 _ q643))
   have q660 := HeckeWeil.Money.payLeft _ _ _ q630 _ (@HeckeWeil.Money.payRight 1733 q487 _ q484 q71 (@HeckeWeil.Money.payRight 1733 _ q585 q485 q71 q579))
   have q661 := HeckeWeil.Money.payLeaf 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 1733 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q662 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998267 (Real.log 1)) _ q661
   have q663 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8665 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q662
   have q664 := HeckeWeil.Money.payLeft _ _ _ q637 _ (HeckeWeil.Money.payRight _ _ _ q474 _ q663)
   let q665 := q488 + q630
   let q666 := q475 + q637
   have q667 := HeckeWeil.Money.payScale 1733 1 (q656 + q665) (q666 + q665) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q665 _ q664)
   have q668 := HeckeWeil.Money.payRight _ _ _ q488 _ (@HeckeWeil.Money.payRight 1733 _ q492 q490 q438 (@HeckeWeil.Money.payLeft 1733 q609 q491 _ q438 (HeckeWeil.Money.payLeaf 0 1733 q438)))
   have q669 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q667 (HeckeWeil.Money.payRight _ _ _ q666 _ q668)
   have q675 := fun (q445 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q446 : Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q447 : q438 = q448 + q449) (q450 : q449 = q451 + q452) (q453 : q42 < q68) (q454 : q42 = q455) (q456 : q68 = q457) (q458 : q46 = q451 + Real.log a)
     (q459 : q452 = Real.log a + Real.log s) (q460 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q33)
     (q461 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q462 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q463 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q464 : q448 = -q465) (q466 : q465 = HeckeWeil.Money.scale 20 q33) (q467 : q47 = q468) (q469 : q36 = q470) (q471 : q39 = q472) => have q498 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q494 _ q482) q497
     (HeckeWeil.Money.weakenEq _ _ q471) :); have q506 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q501 q505 (HeckeWeil.Money.flipEq _ _ q469) :); have q516 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q510 (HeckeWeil.Money.payNeg _ _ _ _ q515)
     (HeckeWeil.Money.weakenEq _ _ q467) :); have q527 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q524 q526 (HeckeWeil.Money.flipEq _ _ q466) :); have q528 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q498 q506)
     (HeckeWeil.Money.stepLL _ _ _ q516 q527) :); have q530 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q523 _ q529) (@HeckeWeil.Money.payNeg 1733 _ _ q465 (@HeckeWeil.Money.payRight 1733 _ _ q523 q465
     (@HeckeWeil.Money.payLeft 1733 q513 _ _ q465 q525))) (HeckeWeil.Money.weakenEq _ _ q464) :); have q547 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q542 q546 (@HeckeWeil.Money.flipEq _ _ q463) :);
     have q552 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q536 _ q545) q551 (@HeckeWeil.Money.flipEq _ _ q462) :); have q561 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q555 q560 (HeckeWeil.Money.weakenEq _ _ q459) :);
     have q571 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q566 q570 (HeckeWeil.Money.flipEq _ _ q458) :); have q572 := (HeckeWeil.Money.stepLL _ _ _ q552 (HeckeWeil.Money.stepLL _ _ _ q561 q571) :); have q573 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q530 q547) q572 :); have q582 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q575 _ q574) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q578 q581) (HeckeWeil.Money.weakenEq _ _ q456) :);
     have q593 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q590 q592 (HeckeWeil.Money.flipEq _ _ q454) :); have q605 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q599 q604 (HeckeWeil.Money.weakenEq _ _ q450) :);
     have q615 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q608 q614 (@HeckeWeil.Money.weakenEq q438 _ q447) :); have q626 := (HeckeWeil.Money.stepLT _ _ _ q615 (HeckeWeil.Money.payLt _ _ _ _ _ _ q622 q625 q461) :);
     have q627 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q582 q593) (HeckeWeil.Money.stepLT _ _ _ q605 q626) :); have q639 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q635 (HeckeWeil.Money.payRight _ _ _ q638 _ q636) q453 :);
     have q640 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q628 q632 q460) q639 :); have q651 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q645 (HeckeWeil.Money.payLeft _ _ _ q650 _ q649) q446 :);
     have q659 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q650 _ q649) q658 q445 :); have q674 := (fun (q473 : q71 ≤ q439) => have q670 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q656 _ q660) q669 q473 :); have q671 := (HeckeWeil.Money.stepTT _ _ _ q651 (HeckeWeil.Money.stepTL _ _ _ q659 q670) :); have q672 := (HeckeWeil.Money.stepTT _ _ _ q627
     (HeckeWeil.Money.stepTT _ _ _ q640 q671) :); have q673 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q528 q573) q672 :); (HeckeWeil.Money.crash _ q673 :) :); (HeckeWeil.Money.refuteLe _ _ q674 :)
   have q676 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q682 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
   have q686 := fun (q677 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q678 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q680 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q677 :); have q681 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13385692 _))) q678 :); have q685 := (fun (q679 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q683 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q682 q679 :); have q684 := (HeckeWeil.Money.stepTT _ _ _ q680 (HeckeWeil.Money.stepTL _ _ _ q681 q683) :);
     (HeckeWeil.Money.crash _ q684 :) :); (HeckeWeil.Money.refuteLe _ _ q685 :)
   have q687 := HeckeWeil.Money.protectCut _ q686 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q688 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q676 1) HeckeWeil.Money.DB.onePos q687
   have q697 := fun (q689 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q690 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q692 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
     (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q689 :);
     have q693 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
     (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q690 :); have q696 := (fun (q691 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q694 := (HeckeWeil.Money.stepTL _ _ _ q693
     (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q691) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q692 q694) :) :); (HeckeWeil.Money.refuteLe _ _ q696 :)
   have q698 := HeckeWeil.Money.protectCut _ q697 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q699 := HeckeWeil.Money.Bridge.cmpLt _ _ _ q676 _ _ _ (HeckeWeil.Money.Bridge.right 1) q378 q698
   have q700 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q410) (HeckeWeil.Money.DB.evenPos _ 20 q350)
   have q701 := HeckeWeil.Money.DB.rpPos _ q89 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q702 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q89 q89
     (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q89)))
   have q703 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q29) q702
   have q704 := HeckeWeil.Money.Translate.yes _ _ q703 (Param.r_eq u.base)
   have q705 := HeckeWeil.Money.stepTL _ _ _ q701 (HeckeWeil.Money.flipEq _ _ q704)
   have q706 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q705) q405
   have q707 := HeckeWeil.Money.DB.mulPP _ _ q706 (HeckeWeil.Money.DB.mulPP _ _ ha hs)
   have q708 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q700 q707)
   have q715 := fun (q710 : 0 < q80) (q711 : 0 ≤ q78) => have q714 := (fun (q712 : q45 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q711 q712) q710 :); (HeckeWeil.Money.refuteLe _ _ q714 :)
   have q716 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q73) (HeckeWeil.Money.DB.evenNN q29 30)
   have q717 := HeckeWeil.Money.protectCut _ q715 (HeckeWeil.Money.protectCut _ q295 q284) q716
   have q718 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ ha hs)
   have q719 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q722 := HeckeWeil.Money.Translate.rdiv (s * ParamV.P u) (q10 ^ 20 :)
   have q723 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q10) (HeckeWeil.Money.NormLemma.qp_nat 19)
   have q724 := HeckeWeil.Money.NormLemma.tr _ _ _ q723 (HeckeWeil.Money.NormLemma.rpnat q10 19)
   have q725 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q10 20) q724
   have q726 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.ticomm s (ParamV.P u)) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q725)
   have q727 := HeckeWeil.Money.NormLemma.ticomm (ParamV.P u * s) q411
   have q728 := HeckeWeil.Money.NormLemma.tr _ _ _ q722 (HeckeWeil.Money.NormLemma.tr _ _ _ q726 q727)
   have q729 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr a) q728
   have q730 := HeckeWeil.Money.NormLemma.tiass q411 (ParamV.P u * s) a
   have q731 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.ticomm s a)
   have q732 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.tiass (ParamV.P u) s a) q731
   have q733 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q411) q732
   have q734 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm a _) (HeckeWeil.Money.NormLemma.tr _ _ _ q730 q733)
   have q735 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q16) (HeckeWeil.Money.NormLemma.tr _ _ _ q729 q734)
   have q736 := HeckeWeil.Money.Translate.yes _ _ q735 (@And.right _ _ hd)
   have q742 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log g)) _ (HeckeWeil.Money.payLeaf 7098368 7098368 q59)
   have q743 := HeckeWeil.Money.payRight _ _ _ q52 _ (HeckeWeil.Money.payRight _ _ _ q58 _ q742)
   have q744 := HeckeWeil.Money.payRight _ _ _ q395 _ (HeckeWeil.Money.payRight _ _ _ q360 _ q743)
   have q745 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log g)
   let q746 := HeckeWeil.Money.scale 14196736 q59
   have q747 := HeckeWeil.Money.payRight _ _ _ q58 _ (HeckeWeil.Money.payRight _ _ _ q746 _ q745)
   have q748 := HeckeWeil.Money.payRight _ _ _ q360 _ (HeckeWeil.Money.payRight _ _ _ q52 _ q747)
   have q749 := HeckeWeil.Money.payLeft _ _ _ q392 _ (HeckeWeil.Money.payRight _ _ _ q395 _ q748)
   have q750 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q392 _ q744) q749
   have q755 := fun (q751 : 0 < q63) => have q754 := (fun (q752 : q56 ≤ 0) => have q753 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q56) q752 :); (HeckeWeil.Money.absurdLe _ _ q753 q751 :) :);
     (HeckeWeil.Money.refuteLe _ _ q754 :)
   let q758 := q58 + (q746 + HeckeWeil.Money.scale 14196736 (Real.log g))
   have q759 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 q51) _ (HeckeWeil.Money.payLeaf 0 7098368 (Real.log q50))
   have q760 := HeckeWeil.Money.payRight _ _ _ q360 _ (HeckeWeil.Money.payLeft _ _ _ q758 _ q759)
   have q761 := HeckeWeil.Money.payLeft _ _ _ q392 _ (HeckeWeil.Money.payRight _ _ _ q395 _ q760)
   let q762 := HeckeWeil.Money.scale 0 (Real.log q50)
   let q763 := q762 + HeckeWeil.Money.scale 7098368 q51
   have q764 := HeckeWeil.Money.payRight _ _ _ q359 _ (HeckeWeil.Money.payLeaf 0 7098368 (Real.log s))
   have q765 := HeckeWeil.Money.payLeft _ _ _ (q763 + q758) _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q764)
   have q766 := HeckeWeil.Money.payLeft _ _ _ q392 _ (HeckeWeil.Money.payRight _ _ _ q395 _ q765)
   let q767 := q359 + HeckeWeil.Money.scale 7098368 (Real.log s) + q48
   have q768 := HeckeWeil.Money.payRight _ _ _ q767 _ (@HeckeWeil.Money.payLeft 7098368 q763 _ q758 q51 (@HeckeWeil.Money.payRight 7098368 _ _ q762 q51 (@HeckeWeil.Money.payLeaf 7098368 7098368 q51)))
   have q769 := HeckeWeil.Money.payLeft _ _ _ q392 _ (HeckeWeil.Money.payRight _ _ _ q395 _ q768)
   let q774 := q29 ^ 52 * s
   let q778 := HeckeWeil.Money.scale 4 q774
   let q780 := HeckeWeil.Money.scale 1 q24 + HeckeWeil.Money.scale 1 q54
   let q781 := HeckeWeil.Money.scale 1 q55 + q778
   let q782 := q780 + q781
   have q783 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q50) _ (HeckeWeil.Money.payLeaf 0 1 q53)
   have q784 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q21) _ q783
   let q785 := HeckeWeil.Money.scale 2 q21
   let q786 := HeckeWeil.Money.scale 0 q53
   have q787 := HeckeWeil.Money.payLeft _ _ _ q786 _ (HeckeWeil.Money.payLeaf 2 1 q50)
   have q788 := HeckeWeil.Money.payLeft _ _ _ q782 _ (HeckeWeil.Money.payRight _ _ _ q785 _ q787)
   have q789 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q782 q21 (@HeckeWeil.Money.payLeft 1 _ _ _ q21 (@HeckeWeil.Money.payLeaf 1 1 q21))) q788
   let q791 := q785 + (HeckeWeil.Money.scale 3 q50 + q786)
   have q792 := HeckeWeil.Money.payRight _ _ _ q791 _ (@HeckeWeil.Money.payLeft 1 _ q780 q781 q54 (@HeckeWeil.Money.payRight 1 _ _ _ q54 (@HeckeWeil.Money.payLeaf 0 1 q54)))
   let q793 := HeckeWeil.Money.scale 0 q54
   have q794 := HeckeWeil.Money.payLeft _ _ _ q793 _ (HeckeWeil.Money.payLeaf 1 1 q24)
   have q795 := HeckeWeil.Money.payRight _ _ _ q791 _ (HeckeWeil.Money.payLeft _ _ _ q781 _ q794)
   let q796 := HeckeWeil.Money.scale 2 q24
   let q797 := q796 + q793
   have q798 := HeckeWeil.Money.payLeft _ _ _ (q797 + q781) _ (@HeckeWeil.Money.payRight 1 _ _ q785 q50 (@HeckeWeil.Money.payLeft 1 _ _ q786 q50 (@HeckeWeil.Money.payLeaf 3 1 q50)))
   let q800 := HeckeWeil.Money.scale 4 q50
   have q801 := HeckeWeil.Money.payRight _ _ _ (q785 + (q800 + q786)) _ (@HeckeWeil.Money.payRight 1 _ q781 q797 q55 (@HeckeWeil.Money.payLeft 1 _ _ q778 q55 (@HeckeWeil.Money.payLeaf 0 1 q55)))
   let q802 := q800 + HeckeWeil.Money.scale 1 q53
   let q803 := HeckeWeil.Money.scale 0 q55
   let q804 := q803 + q778
   have q805 := HeckeWeil.Money.payLeft _ _ _ q804 _ (@HeckeWeil.Money.payRight 1 q793 _ q796 q54 (@HeckeWeil.Money.payLeaf 0 1 q54))
   have q806 := HeckeWeil.Money.payRight _ _ _ (q785 + q802) _ q805
   have q807 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q53 (@HeckeWeil.Money.payRight 1 _ _ q785 q53 (@HeckeWeil.Money.payRight 1 q786 _ q800 q53 (HeckeWeil.Money.payLeaf 0 1 q53)))) q806
   let q809 := HeckeWeil.Money.scale 1 q21 + q802
   have q810 := HeckeWeil.Money.payRight _ _ _ (q796 + HeckeWeil.Money.scale 1 q54) _ (@HeckeWeil.Money.payRight 1 q778 _ q803 q774 (@HeckeWeil.Money.payLeaf 4 1 q774))
   have q813 := HeckeWeil.Money.payRight _ _ _ q809 _ (@HeckeWeil.Money.payRight 1 _ _ q780 q774 (@HeckeWeil.Money.payRight 1 _ _ q803 q774 (@HeckeWeil.Money.payLeaf 5 1 q774)))
   have q815 := HeckeWeil.Money.payRight _ _ _ q809 _ (@HeckeWeil.Money.payRight 2 _ _ q780 q774 (@HeckeWeil.Money.payRight 2 _ _ q803 q774 (@HeckeWeil.Money.payLeaf 6 2 q774)))
   have q817 := HeckeWeil.Money.payRight _ _ _ q809 _ (@HeckeWeil.Money.payRight 4 q804 _ q780 q774 (@HeckeWeil.Money.payRight 4 q778 _ q803 q774 (@HeckeWeil.Money.payLeaf 4 4 q774)))
   let q818 := q803 + HeckeWeil.Money.scale 8 q774
   have q819 := HeckeWeil.Money.payScale 1 4 (q809 + (q780 + q804)) (q809 + (q780 + q818)) q774 q817
   have q820 := HeckeWeil.Money.payRight _ _ _ q780 _ (@HeckeWeil.Money.payLeft 1 q803 _ q778 q55 (@HeckeWeil.Money.payLeaf 0 1 q55))
   have q822 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q53) _ (HeckeWeil.Money.payLeaf 2 2 q50)
   have q823 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q21) _ q822
   have q828 := fun (q770 : q53 = q53) (q771 : q54 = q54) (q772 : q55 = q55) (q773 : q21 ≤ q774) (q775 : q24 ≤ q774) (q776 : 0 < q774) (q777 : q778 < q55) => have q790 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q782 _ q784) q789 (HeckeWeil.Money.weakenEq _ _ q770) :); have q799 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q792 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q795 q798) (HeckeWeil.Money.weakenEq _ _ q771) :);
     have q808 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q801 q807 (HeckeWeil.Money.weakenEq _ _ q772) :); have q811 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q21 (@HeckeWeil.Money.payLeft 1 _ q785 q802 q21
     (@HeckeWeil.Money.payLeaf 1 1 q21))) (HeckeWeil.Money.payRight _ _ _ q809 _ q810) q773 :); have q812 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q790 q799) (HeckeWeil.Money.stepLL _ _ _ q808 q811) :);
     have q814 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q809 q24 (@HeckeWeil.Money.payLeft 1 q780 _ _ q24 (@HeckeWeil.Money.payLeft 1 _ q796 _ q24 (HeckeWeil.Money.payLeaf 1 1 q24)))) q813 q775 :);
     have q816 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 2 _) q815 q776 :); have q821 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q819 (HeckeWeil.Money.payRight _ _ _ q809 _ q820) q777 :); have q827 := (fun
     (q779 : q50 ≤ 0) => have q824 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q782 _ q823) (@HeckeWeil.Money.payZero 2 _) q779 :); have q825 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q814 q816)
     (HeckeWeil.Money.stepTL _ _ _ q821 q824) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q812 q825) :) :); (HeckeWeil.Money.refuteLe _ _ q827 :)
   have q829 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q29 (Nat.cast (OfNat.ofNat (nat_lit 52)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 52) (@HeckeWeil.Money.NormLemma.tr _ _ _
     (@HeckeWeil.Money.NormLemma.co₂ _ q29 q29 _ _ (HeckeWeil.Money.NormLemma.rr q29) (@HeckeWeil.Money.NormLemma.qp_nat 51)) (@HeckeWeil.Money.NormLemma.rpnat q29 51))
   have q830 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q829 (HeckeWeil.Money.NormLemma.rr s)
   have q831 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q21) q830
   have q832 := HeckeWeil.Money.Translate.yes _ _ q831 (@And.right _ _ h₀)
   have q833 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 52 q705) hs
   let q835 := Real.log q774
   let q836 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q835
   have q841 := fun (q834 : q836 < q59) (q837 : 0 < q55) => have q840 := (fun (q838 : q55 ≤ q778) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q55 q59 (@HeckeWeil.Money.Bridge.right q55) _ q778 q836
     (@HeckeWeil.Money.Bridge.dyadic _ q774 q835 (@HeckeWeil.Money.Bridge.right q774) 2) q837 q838) q834 :); (HeckeWeil.Money.refuteLe _ _ q840 :)
   let q843 := q87 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q844 := HeckeWeil.Money.scale 340282366920938463463374607431768211456 q843
   let q845 := Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q95
   let q846 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q57
   let q847 := q59 + Real.log g
   let q848 := Real.log (q29 ^ 52)
   let q849 := q848 + Real.log s
   let q850 := q79 + q46
   let q851 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q81
   let q852 := HeckeWeil.Money.scale 100000000 q90
   let q853 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q64
   have q885 := fun (q842 : q59 ≤ q836 → q844 ≤ q30 → Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → q99 ≤ q87 → Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1 → q99 = q845 → q64 = q846 → q57 = q847 → q42 < q68 → q42 = q455 → q835 = q849 → q68 = q457 → q81 = q850 → q85 = q851 → q33 ≤ q90 → q852 = HeckeWeil.Money.scale 1 q95 → Real.log g ≤ q85 → Real.log
     (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q33 → HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → Real.log 1 = 0 → Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → q79 = -q74 → q74 = HeckeWeil.Money.scale 60 q30 → q848 = HeckeWeil.Money.scale 52 q30 → q47 = q468 → q36 = q470 → q39 = q472 → q853 < q71)
     (q854 : q57 = q847) (q855 : q64 = q846) (q856 : q71 ≤ q853) (q857 : q844 ≤ q30) (q858 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q859 : q99 ≤ q87) (q860 : Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q861 : q99 = q845) (q862 : q42 < q68) (q863 : q42 = q455) (q864 : q835 = q849) (q865 : q68 = q457) (q866 : q81 = q850) (q867 : q85 = q851)
     (q868 : q33 ≤ q90) (q869 : q852 = HeckeWeil.Money.scale 1 q95) (q870 : Real.log g ≤ q85) (q871 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q33) (q872 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q873 : Real.log 1 = 0) (q874 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q875 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q876 : q79 = -q74) (q877 : q74 = HeckeWeil.Money.scale 60 q30) (q878 : q848 = HeckeWeil.Money.scale 52 q30) (q879 : q47 = q468) (q880 : q36 = q470) (q881 : q39 = q472) => have q884 := (fun (q882 : q59 ≤ q836) =>
     have q883 := (q842 q882 q857 q858 q859 q860 q861 q855 q854 q862 q863 q864 q865 q866 q867 q868 q869 q870 q871 q872 q873 q874 q875 q876 q877 q878 q879 q880 q881 :); (HeckeWeil.Money.badPair _ _ q883 q856 :) :);
     (HeckeWeil.Money.refuteLe _ _ q884 :)
   let q915 := q479 + q476 + q477
   let q916 := HeckeWeil.Money.scale 1733 q57
   let q917 := q483 + q916
   let q918 := HeckeWeil.Money.scale 1733 q59 + HeckeWeil.Money.scale 1733 (Real.log g)
   let q919 := q917 + q918
   let q920 := q915 + q919
   let q921 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999740050000000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984 1 + (HeckeWeil.Money.scale 103980 q30 + HeckeWeil.Money.scale 471767473499189085745622555743403448362598399974005
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   let q922 := HeckeWeil.Money.scale 471767473499189085745622555743403448362598400000000 q33
   have q923 := HeckeWeil.Money.payLeft _ _ _ q922 _ (HeckeWeil.Money.payLeaf 0 1733 q39)
   have q924 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229120000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383 (Real.log 1)) _ q923
   have q925 := HeckeWeil.Money.payLeft _ _ _ q920 _ (HeckeWeil.Money.payRight _ _ _ q921 _ q924)
   let q926 := HeckeWeil.Money.scale 1733 q64
   let q927 := q485 + q486
   let q928 := q926 + q927
   let q929 := HeckeWeil.Money.scale 1733 q848
   let q930 := HeckeWeil.Money.scale 1733 q835
   let q931 := HeckeWeil.Money.scale 1733 q74
   let q932 := q931 + HeckeWeil.Money.scale 1733 q79
   let q933 := q929 + q930 + q932
   let q934 := HeckeWeil.Money.scale 1733 q81
   let q935 := q934 + HeckeWeil.Money.scale 1733 q85
   let q936 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625984 q87
   let q937 := HeckeWeil.Money.scale 471767473499189085745622555743403448362598400000000 q90
   let q938 := q935 + (q936 + q937)
   let q939 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625984 q95
   let q940 := q939 + HeckeWeil.Money.scale 471767473499189085745622555743403448362598399974005 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q941 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625984 q99
   let q942 := HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q941
   let q943 := q940 + q942
   let q944 := q938 + q943
   let q945 := q928 + q933 + q944
   have q946 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229120000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383 (Real.log 1)) _
     (@HeckeWeil.Money.payRight 25995 q922 _ q106 q33 (@HeckeWeil.Money.payLeaf 471767473499189085745622555743403448362598400000000 25995 q33))
   have q947 := HeckeWeil.Money.payLeft _ _ _ q920 _ (HeckeWeil.Money.payRight _ _ _ q921 _ q946)
   let q948 := HeckeWeil.Money.scale 471767473499189085745622555743403448362598400025995 q33
   have q949 := HeckeWeil.Money.payScale 1733 15 (q921 + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229120000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383
     (Real.log 1) + (q106 + q922)) + q920 + q945) (q921 + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229120000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383
     (Real.log 1) + (q106 + q948)) + q920 + q945) q33 (HeckeWeil.Money.payLeft _ _ _ q945 _ q947)
   have q951 := HeckeWeil.Money.payLeft _ _ _ q948 _ (HeckeWeil.Money.payLeaf 0 1733 q39)
   have q952 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229120000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383 (Real.log 1)) _ q951
   have q953 := HeckeWeil.Money.payLeft _ _ _ q920 _ (HeckeWeil.Money.payRight _ _ _ q921 _ q952)
   have q954 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q945 _ q953)
   let q955 := q502 + q948
   let q956 := HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229120000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383 (Real.log 1) + q955
   let q957 := q921 + q956
   have q958 := HeckeWeil.Money.payRight _ _ _ q957 _ (@HeckeWeil.Money.payLeft 1733 q915 _ q919 q36 (@HeckeWeil.Money.payLeft 1733 _ _ q477 q36 (@HeckeWeil.Money.payLeft 1733 q479 q508 q476 q36 (HeckeWeil.Money.payLeaf 1733 1733 q36))))
   let q960 := q508 + q476
   let q961 := q960 + q477
   have q962 := HeckeWeil.Money.payRight _ _ _ q961 _ (@HeckeWeil.Money.payLeft 1733 _ q917 q918 q47 (@HeckeWeil.Money.payLeft 1733 q126 q483 q916 q47 (HeckeWeil.Money.payLeaf 0 1733 q47)))
   have q963 := HeckeWeil.Money.payLeft _ _ _ q945 _ (HeckeWeil.Money.payRight _ _ _ q957 _ q962)
   have q964 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1733 (Real.log s)) _ (HeckeWeil.Money.payLeaf 0 1733 q46)
   let q965 := q126 + q916 + q918
   have q966 := HeckeWeil.Money.payLeft _ _ _ q965 _ (HeckeWeil.Money.payRight _ _ _ q960 _ q964)
   have q967 := HeckeWeil.Money.payLeft _ _ _ q945 _ (HeckeWeil.Money.payRight _ _ _ q957 _ q966)
   have q970 := HeckeWeil.Money.payRight _ _ _ q928 _ (@HeckeWeil.Money.payLeft 1733 _ _ q932 q848 (@HeckeWeil.Money.payLeft 1733 _ q929 q930 q848 (@HeckeWeil.Money.payLeaf 0 1733 q848)))
   let q971 := q960 + q517 + q965
   let q972 := q957 + q971
   have q973 := HeckeWeil.Money.payRight _ _ _ q972 _ (HeckeWeil.Money.payLeft _ _ _ q944 _ q970)
   have q974 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399974005
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 103980 90116 q30)
   have q975 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999740050000000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984 1) _ q974
   have q976 := HeckeWeil.Money.payLeft _ _ _ q971 _ (HeckeWeil.Money.payLeft _ _ _ q956 _ q975)
   let q977 := HeckeWeil.Money.scale 0 q848 + q930
   let q978 := q977 + q932
   let q979 := q928 + q978 + q944
   let q980 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999740050000000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984 1 + (HeckeWeil.Money.scale 194096 q30 + HeckeWeil.Money.scale 471767473499189085745622555743403448362598399974005
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q956 + q971 + q979
   have q981 := HeckeWeil.Money.payScale 1733 52 (q972 + q979) q980 q30 (HeckeWeil.Money.payLeft _ _ _ q979 _ q976)
   have q983 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399974005
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 90116 103980 q30)
   have q984 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999740050000000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984 1) _ q983
   have q985 := HeckeWeil.Money.payLeft _ _ _ q971 _ (HeckeWeil.Money.payLeft _ _ _ q956 _ q984)
   let q986 := HeckeWeil.Money.scale 90116 q30 + HeckeWeil.Money.scale 471767473499189085745622555743403448362598399974005
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let q987 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999740050000000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984 1 + q986
   let q988 := q987 + q956 + q971
   have q989 := HeckeWeil.Money.payScale 1733 60 (q988 + q979) q980 q30 (HeckeWeil.Money.payLeft _ _ _ q979 _ q985)
   have q990 := HeckeWeil.Money.payRight _ _ _ q928 _ (@HeckeWeil.Money.payRight 1733 q932 _ q977 q74 (@HeckeWeil.Money.payLeft 1733 q931 _ _ q74 (@HeckeWeil.Money.payLeaf 1733 1733 q74)))
   have q991 := HeckeWeil.Money.payRight _ _ _ q988 _ (HeckeWeil.Money.payLeft _ _ _ q944 _ q990)
   have q993 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3466 q74) _ (HeckeWeil.Money.payLeaf 0 1733 q79)
   have q994 := HeckeWeil.Money.payRight _ _ _ q928 _ (HeckeWeil.Money.payRight _ _ _ q977 _ q993)
   have q995 := HeckeWeil.Money.payRight _ _ _ q988 _ (HeckeWeil.Money.payLeft _ _ _ q944 _ q994)
   have q996 := HeckeWeil.Money.payRight _ _ _ q928 _ (@HeckeWeil.Money.payRight 1733 _ _ q977 q74 (@HeckeWeil.Money.payLeft 1733 q931 _ q146 q74 (@HeckeWeil.Money.payLeaf 1733 1733 q74)))
   have q997 := HeckeWeil.Money.payRight _ _ _ q988 _ (HeckeWeil.Money.payLeft _ _ _ q944 _ q996)
   have q999 := HeckeWeil.Money.payLeft _ _ _ q971 _
     (@HeckeWeil.Money.payLeft 4717674734991890857456225557434034483625983999740050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q987 q956 _
     (@HeckeWeil.Money.payLeft 4717674734991890857456225557434034483625983999740050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q986 _
     (@HeckeWeil.Money.payLeaf 4717674734991890857456225557434034483625984 4717674734991890857456225557434034483625983999740050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   let q1000 := q928 + (q977 + (q931 + q146))
   let q1001 := q1000 + q944
   let q1002 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625984 1 + q986
   let q1003 := q1002 + q956 + q971
   let q1004 := q1003 + q1001
   have q1005 := HeckeWeil.Money.payScale 471767473499189085745622555743403448362598399974005 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1004 (q988 + q1001) 1
     (HeckeWeil.Money.payLeft _ _ _ q1001 _ q999)
   have q1006 := HeckeWeil.Money.payLeaf 471767473499189085745622555743403448362598399974005 471767473499189085745622555743403448362598399974005
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q1007 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 90116 q30) _ q1006
   have q1008 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4717674734991890857456225557434034483625984 1) _ q1007
   have q1009 := HeckeWeil.Money.payLeft _ _ _ q971 _ (HeckeWeil.Money.payLeft _ _ _ q956 _ q1008)
   have q1010 := HeckeWeil.Money.payScale 471767473499189085745622555743403448362598399974005 1 q1004
     (HeckeWeil.Money.scale 4717674734991890857456225557434034483625984 1 + (HeckeWeil.Money.scale 90116 q30 + HeckeWeil.Money.scale 943534946998378171491245111486806896725196799948010
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q956 + q971 + q1001)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q1001 _ q1009)
   have q1013 := HeckeWeil.Money.payRight _ _ _ q938 _ (@HeckeWeil.Money.payLeft 471767473499189085745622555743403448362598399974005 q940 _ q942 _ (@HeckeWeil.Money.payRight 471767473499189085745622555743403448362598399974005 _ _ q939 _
     (@HeckeWeil.Money.payLeaf 471767473499189085745622555743403448362598399974005 471767473499189085745622555743403448362598399974005 _)))
   have q1014 := HeckeWeil.Money.payRight _ _ _ q1003 _ (HeckeWeil.Money.payRight _ _ _ q1000 _ q1013)
   have q1016 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383 4717674734991890857456225557434034483625984
     (Real.log 1)
   have q1017 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229120000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1016
   have q1018 := HeckeWeil.Money.payRight _ _ _ q1002 _ (HeckeWeil.Money.payLeft _ _ _ q955 _ q1017)
   let q1019 := q939 + HeckeWeil.Money.scale 943534946998378171491245111486806896725196799948010 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q1020 := q1019 + q942
   let q1021 := q1000 + (q938 + q1020)
   have q1022 := HeckeWeil.Money.payLeft _ _ _ q1021 _ (HeckeWeil.Money.payLeft _ _ _ q971 _ q1018)
   have q1024 := HeckeWeil.Money.payLeft _ _ _ q1020 _ (@HeckeWeil.Money.payRight 471767473499189085745622555743403448362598400000000 _ _ q935 q90
     (@HeckeWeil.Money.payRight 471767473499189085745622555743403448362598400000000 q251 q937 q936 q90 (@HeckeWeil.Money.payLeaf 0 471767473499189085745622555743403448362598400000000 q90)))
   let q1025 := q1002 + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229120000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999407660955994448630372326846354512984808611367
     (Real.log 1) + q955) + q971
   have q1026 := HeckeWeil.Money.payRight _ _ _ q1025 _ (HeckeWeil.Money.payRight _ _ _ q1000 _ q1024)
   let q1027 := q936 + q251
   let q1028 := q935 + q1027
   let q1029 := q1025 + (q1000 + (q1028 + q1020))
   have q1030 := HeckeWeil.Money.payScale 4717674734991890857456225557434034483625984 100000000 q1029 (q1025 + q1021) q90 q1026
   have q1031 := HeckeWeil.Money.payRight _ _ _ q1028 _ (@HeckeWeil.Money.payLeft 4717674734991890857456225557434034483625984 q1019 _ q942 q95 (@HeckeWeil.Money.payLeft 4717674734991890857456225557434034483625984 q939 _ _ q95
     (@HeckeWeil.Money.payLeaf 4717674734991890857456225557434034483625984 4717674734991890857456225557434034483625984 q95)))
   have q1032 := HeckeWeil.Money.payRight _ _ _ q1025 _ (HeckeWeil.Money.payRight _ _ _ q1000 _ q1031)
   let q1033 := HeckeWeil.Money.scale 9435349469983781714912451114868068967251968 q95 + HeckeWeil.Money.scale 943534946998378171491245111486806896725196799948010 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q942
   have q1034 := HeckeWeil.Money.payScale 4717674734991890857456225557434034483625984 1 q1029 (q1025 + (q1000 + (q1028 + q1033))) q95 q1032
   have q1037 := HeckeWeil.Money.payLeft _ _ _ q1033 _ (@HeckeWeil.Money.payLeft 1733 _ q935 q1027 q85 (@HeckeWeil.Money.payRight 1733 q268 _ q934 q85 (@HeckeWeil.Money.payLeaf 0 1733 q85)))
   have q1038 := HeckeWeil.Money.payRight _ _ _ q1025 _ (HeckeWeil.Money.payRight _ _ _ q1000 _ q1037)
   have q1039 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229120000 1733 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1040 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999407660955994448630372326846354512984808611367
     (Real.log 1)) _ q1039
   have q1041 := HeckeWeil.Money.payRight _ _ _ q1002 _ (HeckeWeil.Money.payLeft _ _ _ q955 _ q1040)
   let q1042 := q934 + q268 + q1027
   let q1043 := q1042 + q1033
   have q1044 := HeckeWeil.Money.payLeft _ _ _ (q1000 + q1043) _ (HeckeWeil.Money.payLeft _ _ _ q971 _ q1041)
   have q1045 := HeckeWeil.Money.payLeft _ _ _ q1033 _ (@HeckeWeil.Money.payLeft 1733 _ _ q1027 q81 (@HeckeWeil.Money.payLeft 1733 q934 _ q268 q81 (@HeckeWeil.Money.payLeaf 1733 1733 q81)))
   let q1046 := q1002 + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229121733 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999407660955994448630372326846354512984808611367 (Real.log 1) + q955)
   let q1047 := q1046 + q971
   have q1048 := HeckeWeil.Money.payRight _ _ _ q1047 _ (HeckeWeil.Money.payRight _ _ _ q1000 _ q1045)
   have q1050 := HeckeWeil.Money.payLeft _ _ _ q1043 _ (@HeckeWeil.Money.payRight 1733 _ q978 q928 q79 (@HeckeWeil.Money.payRight 1733 _ q932 q977 q79 (@HeckeWeil.Money.payRight 1733 q146 _ q931 q79 (HeckeWeil.Money.payLeaf 0 1733 q79))))
   have q1051 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1047 _ q1050) (@HeckeWeil.Money.payLeft 1733 q1047 _ _ q46 (@HeckeWeil.Money.payRight 1733 q971 _ q1046 q46 q966))
   have q1053 := HeckeWeil.Money.payLeft _ _ _ q978 _ (@HeckeWeil.Money.payRight 1733 _ q927 q926 q68 (@HeckeWeil.Money.payLeft 1733 q301 q485 q486 q68 (@HeckeWeil.Money.payLeaf 0 1733 q68)))
   have q1054 := HeckeWeil.Money.payRight _ _ _ (q1046 + (q961 + q965)) _ (HeckeWeil.Money.payLeft _ _ _ q1043 _ q1053)
   have q1055 := HeckeWeil.Money.payLeft _ _ _ q1043 _ (@HeckeWeil.Money.payLeft 1733 _ _ q978 q71 (@HeckeWeil.Money.payRight 1733 _ _ q926 q71 (@HeckeWeil.Money.payRight 1733 q486 q584 q301 q71 (HeckeWeil.Money.payLeaf 1733 1733 q71))))
   let q1056 := q1046 + (q961 + q919)
   have q1057 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1733 _ _ _ q47 (@HeckeWeil.Money.payRight 1733 _ _ q1046 q47 q962)) (HeckeWeil.Money.payRight _ _ _ q1056 _ q1055)
   let q1059 := q301 + q584
   let q1060 := q926 + q1059
   have q1061 := HeckeWeil.Money.payRight _ _ _ q1060 _ (@HeckeWeil.Money.payLeft 1733 _ q977 q932 q835 (@HeckeWeil.Money.payRight 1733 _ q930 _ q835 (@HeckeWeil.Money.payLeaf 0 1733 q835)))
   have q1062 := HeckeWeil.Money.payRight _ _ _ q1056 _ (HeckeWeil.Money.payLeft _ _ _ q1043 _ q1061)
   have q1063 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q835) _ (HeckeWeil.Money.payLeaf 0 1733 q848)
   have q1064 := HeckeWeil.Money.payRight _ _ _ q1060 _ (HeckeWeil.Money.payLeft _ _ _ q932 _ q1063)
   have q1065 := HeckeWeil.Money.payRight _ _ _ q1056 _ (HeckeWeil.Money.payLeft _ _ _ q1043 _ q1064)
   have q1066 := HeckeWeil.Money.payLeft _ _ _ q919 _ (@HeckeWeil.Money.payRight 1733 q477 _ q960 _ (@HeckeWeil.Money.payLeft 1733 _ _ _ _ (@HeckeWeil.Money.payLeaf 1733 1733 _)))
   let q1067 := q929 + HeckeWeil.Money.scale 0 q835 + q932
   let q1068 := q1060 + q1067 + q1043
   have q1069 := HeckeWeil.Money.payLeft _ _ _ q1068 _ (HeckeWeil.Money.payRight _ _ _ q1046 _ q1066)
   have q1073 := HeckeWeil.Money.payLeft _ _ _ q919 _ (@HeckeWeil.Money.payLeft 1733 _ q960 q477 q36 (@HeckeWeil.Money.payLeft 1733 q479 q508 q476 q36 (HeckeWeil.Money.payLeaf 1733 1733 q36)))
   have q1074 := HeckeWeil.Money.payLeft _ _ _ q1068 _ (HeckeWeil.Money.payRight _ _ _ q1046 _ q1073)
   have q1075 := HeckeWeil.Money.payRight _ _ _ q1046 _ (@HeckeWeil.Money.payLeft 1733 q915 _ q919 q42 (@HeckeWeil.Money.payLeft 1733 _ _ q477 q42 (@HeckeWeil.Money.payRight 1733 q476 q596 q479 q42 (HeckeWeil.Money.payLeaf 1733 1733 q42))))
   let q1077 := q479 + q596 + q477
   have q1078 := HeckeWeil.Money.payRight _ _ _ q1077 _ (@HeckeWeil.Money.payLeft 1733 _ q917 q918 q57 (@HeckeWeil.Money.payRight 1733 _ q916 q483 q57 (@HeckeWeil.Money.payLeaf 0 1733 q57)))
   have q1079 := HeckeWeil.Money.payLeft _ _ _ q1068 _ (HeckeWeil.Money.payRight _ _ _ q1046 _ q1078)
   have q1080 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1733 (Real.log g)) _ (HeckeWeil.Money.payLeaf 1733 1733 q59)
   have q1081 := HeckeWeil.Money.payRight _ _ _ (q483 + HeckeWeil.Money.scale 0 q57) _ q1080
   have q1082 := HeckeWeil.Money.payRight _ _ _ q1046 _ (HeckeWeil.Money.payRight _ _ _ q1077 _ q1081)
   let q1083 := HeckeWeil.Money.scale 3466 q59
   have q1084 := HeckeWeil.Money.payRight _ _ _ q1083 _ (HeckeWeil.Money.payLeaf 1733 1733 (Real.log g))
   have q1085 := HeckeWeil.Money.payRight _ _ _ (q483 + HeckeWeil.Money.scale 0 q57) _ q1084
   have q1086 := HeckeWeil.Money.payRight _ _ _ q1046 _ (HeckeWeil.Money.payRight _ _ _ q1077 _ q1085)
   have q1087 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1068 _ q1082) (HeckeWeil.Money.payLeft _ _ _ q1068 _ q1086)
   have q1089 := HeckeWeil.Money.payLeft _ _ _ q1043 _ (@HeckeWeil.Money.payLeft 1733 _ q1060 q1067 q64 (@HeckeWeil.Money.payLeft 1733 q389 q926 q1059 q64 (@HeckeWeil.Money.payLeaf 0 1733 q64)))
   let q1090 := q1083 + HeckeWeil.Money.scale 3466 (Real.log g)
   let q1091 := q1077 + (q483 + HeckeWeil.Money.scale 0 q57 + q1090)
   have q1092 := HeckeWeil.Money.payRight _ _ _ (q1046 + q1091) _ q1089
   have q1093 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229121733 1733 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1094 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999407660955994448630372326846354512984808611367
     (Real.log 1)) _ q1093
   have q1095 := HeckeWeil.Money.payRight _ _ _ q1002 _ (HeckeWeil.Money.payLeft _ _ _ q955 _ q1094)
   let q1096 := q389 + q1059 + q1067
   let q1097 := q1096 + q1043
   have q1098 := HeckeWeil.Money.payLeft _ _ _ q1097 _ (HeckeWeil.Money.payLeft _ _ _ q1091 _ q1095)
   have q1099 := HeckeWeil.Money.payRight _ _ _ q1077 _ (@HeckeWeil.Money.payLeft 1733 _ q917 q1090 q57 (@HeckeWeil.Money.payRight 1733 _ q916 q483 q57 (@HeckeWeil.Money.payLeaf 0 1733 q57)))
   let q1100 := q1002 + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229123466 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999407660955994448630372326846354512984808611367 (Real.log 1) + q955)
   have q1101 := HeckeWeil.Money.payLeft _ _ _ q1097 _ (HeckeWeil.Money.payRight _ _ _ q1100 _ q1099)
   have q1104 := HeckeWeil.Money.payRight _ _ _ q1042 _ (@HeckeWeil.Money.payRight 4717674734991890857456225557434034483625984 _ q942 q1019 _ (@HeckeWeil.Money.payLeft 4717674734991890857456225557434034483625984 _ _ q941 _
     (@HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999398225606524464848657414395239644915841359399 4717674734991890857456225557434034483625984 _)))
   let q1105 := q1077 + (q917 + q1090)
   let q1106 := q1100 + q1105
   have q1107 := HeckeWeil.Money.payRight _ _ _ q1106 _ (HeckeWeil.Money.payRight _ _ _ q1096 _ q1104)
   have q1108 := HeckeWeil.Money.payRight _ _ _ q1042 _ (@HeckeWeil.Money.payLeft 4717674734991890857456225557434034483625984 q1019 _ q942 q95 (@HeckeWeil.Money.payLeft 4717674734991890857456225557434034483625984 q939 _ _ q95
     (@HeckeWeil.Money.payLeaf 4717674734991890857456225557434034483625984 4717674734991890857456225557434034483625984 q95)))
   have q1109 := HeckeWeil.Money.payRight _ _ _ q1106 _ (HeckeWeil.Money.payRight _ _ _ q1096 _ q1108)
   have q1110 := HeckeWeil.Money.payLeaf 4717674734991890857456225557434034483625984 4717674734991890857456225557434034483625984 q99
   have q1111 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999398225606524464848657414395239644915841359399 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1110
   have q1112 := HeckeWeil.Money.payRight _ _ _ q1042 _ (HeckeWeil.Money.payRight _ _ _ q1019 _ q1111)
   have q1113 := HeckeWeil.Money.payRight _ _ _ q1106 _ (HeckeWeil.Money.payRight _ _ _ q1096 _ q1112)
   have q1115 := HeckeWeil.Money.payLeaf 3466 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229120000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1116 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999407660955994448630372326846354512984808611367
     (Real.log 1)) _ q1115
   have q1117 := HeckeWeil.Money.payRight _ _ _ q1002 _ (HeckeWeil.Money.payLeft _ _ _ q955 _ q1116)
   let q1118 := HeckeWeil.Money.scale 9435349469983781714912451114868068967251968 q99
   let q1119 := HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999398225606524464848657414395239644915841359399 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q1118
   let q1120 := q1096 + (q1042 + (q1019 + q1119))
   have q1121 := HeckeWeil.Money.payLeft _ _ _ q1120 _ (HeckeWeil.Money.payLeft _ _ _ q1105 _ q1117)
   let q1122 := HeckeWeil.Money.scale 3466 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999407660955994448630372326846354512984808611367 (Real.log 1) + q955
   let q1123 := q1002 + q1122 + q1105 + q1120
   have q1124 := HeckeWeil.Money.payScale 680564733841876926926749214863536422911999999962500000000000000000000000000000000000000000000000000000000000680564733841876926926749214863536422912 10000 q1123 (q1106 + q1120) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q1121
   have q1125 := HeckeWeil.Money.payLeft _ _ _ q1105 _
     (@HeckeWeil.Money.payLeft 4717674734991890857456225557434034483625983999740050000000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984 q1002 _ q1122 _
     (@HeckeWeil.Money.payLeft 4717674734991890857456225557434034483625983999740050000000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984 _ _ q986 _
     (@HeckeWeil.Money.payLeaf 4717674734991890857456225557434034483625984 4717674734991890857456225557434034483625983999740050000000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984 _)))
   let q1126 := HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999740050000000000000000000000000000000000000000000000000000000009435349469983781714912451114868068967251968 1 + q986
   let q1127 := q1126 + q1122 + q1105
   have q1128 := HeckeWeil.Money.payScale 680564733841876926926749214863536422911999999962500000000000000000000000000000000000000000000000000000000000680564733841876926926749214863536422912 6932 q1123 (q1127 + q1120) 1
     (HeckeWeil.Money.payLeft _ _ _ q1120 _ q1125)
   have q1130 := HeckeWeil.Money.payRight _ _ _ q1042 _ (@HeckeWeil.Money.payLeft 471767473499189085745622555743403448362598399974005 q940 q1019 q1119 _
     (@HeckeWeil.Money.payRight 471767473499189085745622555743403448362598399974005 _ _ q939 _ (@HeckeWeil.Money.payLeaf 471767473499189085745622555743403448362598399974005 471767473499189085745622555743403448362598399974005 _)))
   have q1131 := HeckeWeil.Money.payRight _ _ _ q1127 _ (HeckeWeil.Money.payRight _ _ _ q1096 _ q1130)
   have q1132 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3466 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999407660955994448630372326846354512984808611367 (Real.log 1)) _
     (@HeckeWeil.Money.payRight 471767473499189085745622555743403448362598399974005 q948 _ q502 q33 (@HeckeWeil.Money.payLeaf 471767473499189085745622555743403448362598400025995 471767473499189085745622555743403448362598399974005 q33))
   have q1133 := HeckeWeil.Money.payLeft _ _ _ q1105 _ (HeckeWeil.Money.payRight _ _ _ q1126 _ q1132)
   let q1134 := q940 + q1119
   let q1135 := q1096 + (q1042 + q1134)
   let q1137 := q1126 + (HeckeWeil.Money.scale 3466 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999407660955994448630372326846354512984808611367
     (Real.log 1) + (q502 + HeckeWeil.Money.scale 943534946998378171491245111486806896725196800000000 q33))
   have q1138 := HeckeWeil.Money.payRight _ _ _ q1137 _ (@HeckeWeil.Money.payRight 1733 _ _ q1077 _ (@HeckeWeil.Money.payRight 1733 _ q1090 q917 _ q1084))
   have q1139 := HeckeWeil.Money.payLeft _ _ _ q1134 _ (@HeckeWeil.Money.payLeft 1733 _ q935 q1027 q85 (@HeckeWeil.Money.payRight 1733 q268 _ q934 q85 (@HeckeWeil.Money.payLeaf 0 1733 q85)))
   let q1140 := q917 + (q1083 + HeckeWeil.Money.scale 1733 (Real.log g))
   let q1141 := q1077 + q1140
   have q1142 := HeckeWeil.Money.payRight _ _ _ (q1137 + q1141) _ (HeckeWeil.Money.payRight _ _ _ q1096 _ q1139)
   have q1145 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3466 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999407660955994448630372326846354512984808611367 (Real.log 1)) _
     (@HeckeWeil.Money.payRight 471767473499189085745622555743403448362598400000000 q922 _ q502 q33 (@HeckeWeil.Money.payLeaf 471767473499189085745622555743403448362598400000000 471767473499189085745622555743403448362598400000000 q33))
   have q1146 := HeckeWeil.Money.payLeft _ _ _ q1141 _ (HeckeWeil.Money.payRight _ _ _ q1126 _ q1145)
   have q1147 := HeckeWeil.Money.payLeft _ _ _ (q1096 + (q1028 + q1134)) _ q1146
   have q1148 := HeckeWeil.Money.payLeft _ _ _ q1134 _ (@HeckeWeil.Money.payRight 471767473499189085745622555743403448362598400000000 q1027 _ q935 q90
     (@HeckeWeil.Money.payRight 471767473499189085745622555743403448362598400000000 q251 q937 q936 q90 (@HeckeWeil.Money.payLeaf 0 471767473499189085745622555743403448362598400000000 q90)))
   let q1149 := q502 + q922
   let q1150 := q1126 + (HeckeWeil.Money.scale 3466 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999407660955994448630372326846354512984808611367 (Real.log 1) + q1149)
   have q1151 := HeckeWeil.Money.payRight _ _ _ (q1150 + q1141) _ (HeckeWeil.Money.payRight _ _ _ q1096 _ q1148)
   have q1153 := HeckeWeil.Money.payLeft _ _ _ q1140 _ (@HeckeWeil.Money.payLeft 1733 _ _ q477 q42 (@HeckeWeil.Money.payRight 1733 q476 q596 q479 q42 (HeckeWeil.Money.payLeaf 1733 1733 q42)))
   let q1154 := q938 + q1134
   have q1155 := HeckeWeil.Money.payLeft _ _ _ (q1096 + q1154) _ (HeckeWeil.Money.payRight _ _ _ q1150 _ q1153)
   have q1156 := HeckeWeil.Money.payLeft _ _ _ q1067 _ (@HeckeWeil.Money.payRight 1733 q1059 _ q389 q68 (@HeckeWeil.Money.payLeft 1733 q301 q485 q584 q68 (@HeckeWeil.Money.payLeaf 0 1733 q68)))
   let q1157 := q915 + q1140
   let q1158 := q1150 + q1157
   have q1159 := HeckeWeil.Money.payRight _ _ _ q1158 _ (HeckeWeil.Money.payLeft _ _ _ q1154 _ q1156)
   have q1161 := HeckeWeil.Money.payRight _ _ _ q938 _
     (@HeckeWeil.Money.payRight 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999398225606524464848657414395239644915841359399 _ q1119 q940 _
     (@HeckeWeil.Money.payLeft 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999398225606524464848657414395239644915841359399 _ _ q1118 _
     (@HeckeWeil.Money.payLeaf 0 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999398225606524464848657414395239644915841359399 _)))
   let q1162 := q389 + (q485 + q584)
   let q1163 := q1162 + q1067
   have q1164 := HeckeWeil.Money.payRight _ _ _ q1158 _ (HeckeWeil.Money.payRight _ _ _ q1163 _ q1161)
   have q1165 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999407660955994448630372326846354512984808611367 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999398225606524464848657414395239644915841359399
     (Real.log 1)
   have q1166 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3466 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1165
   have q1167 := HeckeWeil.Money.payRight _ _ _ q1126 _ (HeckeWeil.Money.payLeft _ _ _ q1149 _ q1166)
   have q1168 := HeckeWeil.Money.payLeft _ _ _ (q1163 + (q938 + (q940 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1118)))) _ (HeckeWeil.Money.payLeft _ _ _ q1157 _ q1167)
   have q1170 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1110
   have q1171 := HeckeWeil.Money.payRight _ _ _ q938 _ (HeckeWeil.Money.payRight _ _ _ q940 _ q1170)
   let q1172 := q1126 + (HeckeWeil.Money.scale 3466 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 13611294676837538538534984297270728458239999999249999999999999999999999999999999999999999999999999999999998805886562518913479029741241594157900649970766
     (Real.log 1) + q1149) + q1157
   have q1173 := HeckeWeil.Money.payRight _ _ _ q1172 _ (HeckeWeil.Money.payRight _ _ _ q1163 _ q1171)
   let q1174 := q940 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q941)
   have q1175 := HeckeWeil.Money.payLeft _ _ _ q1174 _ (@HeckeWeil.Money.payRight 4717674734991890857456225557434034483625984 _ _ q935 q87 (@HeckeWeil.Money.payLeft 4717674734991890857456225557434034483625984 q936 _ q937 q87
     (@HeckeWeil.Money.payLeaf 4717674734991890857456225557434034483625984 4717674734991890857456225557434034483625984 q87)))
   have q1176 := HeckeWeil.Money.payRight _ _ _ q1172 _ (HeckeWeil.Money.payRight _ _ _ q1163 _ q1175)
   have q1179 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383
     (Real.log 1)
   have q1180 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3466 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1179
   have q1181 := HeckeWeil.Money.payRight _ _ _ q1126 _ (HeckeWeil.Money.payLeft _ _ _ q1149 _ q1180)
   let q1182 := q935 + (HeckeWeil.Money.scale 9435349469983781714912451114868068967251968 q87 + q937)
   let q1183 := q1163 + (q1182 + q1174)
   have q1184 := HeckeWeil.Money.payLeft _ _ _ q1183 _ (HeckeWeil.Money.payLeft _ _ _ q1157 _ q1181)
   have q1185 := HeckeWeil.Money.payLeaf 3466 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1186 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383
     (Real.log 1)) _ q1185
   have q1187 := HeckeWeil.Money.payRight _ _ _ q1126 _ (HeckeWeil.Money.payLeft _ _ _ q1149 _ q1186)
   have q1188 := HeckeWeil.Money.payLeft _ _ _ q1183 _ (HeckeWeil.Money.payLeft _ _ _ q1157 _ q1187)
   let q1189 := q1126 + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324988849 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383
     (Real.log 1) + q1149) + q1157
   have q1190 := HeckeWeil.Money.payScale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383 1 (q1126 + (HeckeWeil.Money.scale 3466
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383
     (Real.log 1) + q1149) + q1157 + q1183) (q1189 + q1183) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1188
   have q1191 := HeckeWeil.Money.payRight _ _ _ q1182 _
     (@HeckeWeil.Money.payRight 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383 _ q942 q940 _
     (@HeckeWeil.Money.payLeft 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383 _ _ q941 _
     (@HeckeWeil.Money.payLeaf 0 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383 _)))
   have q1192 := HeckeWeil.Money.payRight _ _ _ q1189 _ (HeckeWeil.Money.payRight _ _ _ q1163 _ q1191)
   have q1194 := HeckeWeil.Money.payLeft _ _ _ q943 _ (@HeckeWeil.Money.payRight 4717674734991890857456225557434034483625984 _ _ q935 q87 (@HeckeWeil.Money.payLeft 4717674734991890857456225557434034483625984 q936 _ q937 q87
     (@HeckeWeil.Money.payLeaf 4717674734991890857456225557434034483625984 4717674734991890857456225557434034483625984 q87)))
   let q1195 := HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229114801 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383 (Real.log 1) + q1149
   let q1196 := q987 + q1195 + q1157
   have q1197 := HeckeWeil.Money.payRight _ _ _ q1196 _ (HeckeWeil.Money.payRight _ _ _ q1163 _ q1194)
   have q1198 := HeckeWeil.Money.payLeaf 4717674734991890857456225557434034483625983999740050000000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984 4717674734991890857456225557434034483625984 1
   have q1199 := HeckeWeil.Money.payLeft _ _ _ q1195 _ (HeckeWeil.Money.payLeft _ _ _ q986 _ q1198)
   let q1200 := q1163 + (q1182 + q943)
   have q1201 := HeckeWeil.Money.payLeft _ _ _ q1200 _ (HeckeWeil.Money.payLeft _ _ _ q1157 _ q1199)
   have q1202 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324988849 603862366078962029754396871351556413904125952
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1203 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383
     (Real.log 1)) _ q1202
   have q1204 := HeckeWeil.Money.payRight _ _ _ q1126 _ (HeckeWeil.Money.payLeft _ _ _ q1149 _ q1203)
   have q1205 := HeckeWeil.Money.payLeft _ _ _ q1200 _ (HeckeWeil.Money.payLeft _ _ _ q1157 _ q1204)
   let q1206 := q1189 + q1200
   have q1207 := HeckeWeil.Money.payScale 4717674734991890857456225557434034483625984 128 q1206 (q1126 + q1195 + q1157 + q1200) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1205
   have q1208 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1197 q1201) (HeckeWeil.Money.payNeg _ _ _ _ q1207)
   let q1209 := q1163 + q944
   have q1210 := HeckeWeil.Money.payScale 13864 340282366920938463463374607431768211456 (q1196 + q1209) q1206 q843 q1208
   have q1211 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 471767473499189085745622555743403448362598399974005
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeaf 90116 13864 q30)
   have q1212 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4717674734991890857456225557434034483625983999740050000000000000000000000000000000000000000000000000000000004717674734991890857456225557434034483625984 1) _ q1211
   have q1213 := HeckeWeil.Money.payLeft _ _ _ q1157 _ (HeckeWeil.Money.payLeft _ _ _ q1195 _ q1212)
   have q1215 := HeckeWeil.Money.payRight _ _ _ q915 _ (@HeckeWeil.Money.payRight 1733 q918 _ q917 q59 q1080)
   let q1216 := q921 + q1195
   have q1217 := HeckeWeil.Money.payLeft _ _ _ q1209 _ (HeckeWeil.Money.payRight _ _ _ q1216 _ q1215)
   have q1218 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229114801 3466 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1219 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383
     (Real.log 1)) _ q1218
   have q1220 := HeckeWeil.Money.payRight _ _ _ q921 _ (HeckeWeil.Money.payLeft _ _ _ q1149 _ q1219)
   have q1221 := HeckeWeil.Money.payLeft _ _ _ q1209 _ (HeckeWeil.Money.payLeft _ _ _ q920 _ q1220)
   let q1222 := q921 + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229118267 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383
     (Real.log 1) + q1149) + q920
   have q1223 := HeckeWeil.Money.payScale 1733 2 (q1216 + q920 + q1209) (q1222 + q1209) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1221
   have q1224 := HeckeWeil.Money.payRight _ _ _ q1162 _ (@HeckeWeil.Money.payLeft 1733 _ _ q932 q835 (@HeckeWeil.Money.payRight 1733 _ q930 q929 q835 (@HeckeWeil.Money.payLeaf 0 1733 q835)))
   have q1225 := HeckeWeil.Money.payRight _ _ _ q1222 _ (HeckeWeil.Money.payLeft _ _ _ q944 _ q1224)
   have q1227 := HeckeWeil.Money.payLeft _ _ _ q944 _ (@HeckeWeil.Money.payLeft 1733 _ q1162 q933 q71 (@HeckeWeil.Money.payRight 1733 q927 _ q389 q71 (@HeckeWeil.Money.payRight 1733 q486 q584 q485 q71
     (HeckeWeil.Money.payLeaf 1733 1733 q71))))
   have q1228 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229118267 1733 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1229 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383
     (Real.log 1)) _ q1228
   have q1230 := HeckeWeil.Money.payRight _ _ _ q921 _ (HeckeWeil.Money.payLeft _ _ _ q1149 _ q1229)
   let q1231 := q389 + q927 + q933 + q944
   have q1232 := HeckeWeil.Money.payLeft _ _ _ q1231 _ (HeckeWeil.Money.payLeft _ _ _ q920 _ q1230)
   let q1233 := q921 + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999625000000000000000000000000000000000000000000000000000000000006805647338418769269267492148635364229120000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999624999999999999999999999999999999999999999999999999999999999402943281259456739514870620797078950324985383
     (Real.log 1) + q1149) + q920
   have q1234 := HeckeWeil.Money.payScale 1733 1 (q1222 + q1231) (q1233 + q1231) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1232
   have q1235 := HeckeWeil.Money.payLeft _ _ _ q944 _ (@HeckeWeil.Money.payLeft 1733 _ q928 q933 q64 (@HeckeWeil.Money.payLeft 1733 q389 q926 q927 q64 (@HeckeWeil.Money.payLeaf 0 1733 q64)))
   have q1236 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1234 (HeckeWeil.Money.payRight _ _ _ q1233 _ q1235)
   have q1242 := fun (q886 : q59 ≤ q836) (q887 : q844 ≤ q30) (q888 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q889 : q99 ≤ q87)
     (q890 : Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q891 : q99 = q845) (q892 : q64 = q846) (q893 : q57 = q847) (q894 : q42 < q68) (q895 : q42 = q455) (q896 : q835 = q849) (q897 : q68 = q457)
     (q898 : q81 = q850) (q899 : q85 = q851) (q900 : q33 ≤ q90) (q901 : q852 = HeckeWeil.Money.scale 1 q95) (q902 : Real.log g ≤ q85) (q903 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q33) (q904 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q905 : Real.log 1 = 0) (q906 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q907 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q908 : q79 = -q74) (q909 : q74 = HeckeWeil.Money.scale 60 q30) (q910 : q848 = HeckeWeil.Money.scale 52 q30) (q911 : q47 = q468) (q912 : q36 = q470) (q913 : q39 = q472) => have q950 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q945 _ q925) q949 (HeckeWeil.Money.weakenEq _ _ q913) :); have q959 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q954 (HeckeWeil.Money.payLeft _ _ _ q945 _ q958) (HeckeWeil.Money.flipEq _ _ q912) :);
     have q968 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q963 (HeckeWeil.Money.payNeg _ _ _ _ q967) (HeckeWeil.Money.weakenEq _ _ q911) :); have q969 := (HeckeWeil.Money.stepLL _ _ _ q950 (HeckeWeil.Money.stepLL _ _ _ q959 q968) :);
     have q982 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q973 q981 (HeckeWeil.Money.weakenEq _ _ q910) :); have q992 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q989 q991 (HeckeWeil.Money.flipEq _ _ q909) :);
     have q998 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q995 (HeckeWeil.Money.payNeg _ _ _ _ q997) (@HeckeWeil.Money.weakenEq q79 _ q908) :); have q1011 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1005 q1010 (@HeckeWeil.Money.flipEq _ _ q907) :);
     have q1012 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q982 q992) (HeckeWeil.Money.stepLL _ _ _ q998 q1011) :); have q1015 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1001 _ q1009) q1014
     (@HeckeWeil.Money.flipEq _ _ q906) :); have q1023 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 4717674734991890857456225557434034483625984 _) q1022 (HeckeWeil.Money.flipEq _ _ q905) :);
     have q1035 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1030 q1034 (HeckeWeil.Money.weakenEq _ _ q901) :); have q1036 := (HeckeWeil.Money.stepLL _ _ _ q1015 (HeckeWeil.Money.stepLL _ _ _ q1023 q1035) :);
     have q1049 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1038 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1044 q1048) (HeckeWeil.Money.weakenEq _ _ q899) :); have q1052 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1048 q1051
     (HeckeWeil.Money.weakenEq _ _ q898) :); have q1058 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1054 q1057 (HeckeWeil.Money.weakenEq _ _ q897) :); have q1070 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1062
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1065 q1069) (HeckeWeil.Money.weakenEq _ _ q896) :); have q1071 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1049 q1052) (HeckeWeil.Money.stepLL _ _ _ q1058 q1070) :);
     have q1072 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q969 q1012) (HeckeWeil.Money.stepLL _ _ _ q1036 q1071) :); have q1076 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1074 q1069)
     (HeckeWeil.Money.payLeft _ _ _ q1068 _ q1075) (HeckeWeil.Money.flipEq _ _ q895) :); have q1088 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1079 q1087 (HeckeWeil.Money.weakenEq _ _ q893) :);
     have q1102 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1092 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1098 q1101) (HeckeWeil.Money.weakenEq _ _ q892) :); have q1103 := (HeckeWeil.Money.stepLL _ _ _ q1076
     (HeckeWeil.Money.stepLL _ _ _ q1088 q1102) :); have q1114 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1107 q1109) q1113 (HeckeWeil.Money.flipEq _ _ q891) :);
     have q1129 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1124 q1128 q904 :); have q1136 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1131 (HeckeWeil.Money.payLeft _ _ _ q1135 _ q1133) q903 :); have q1143 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q1135 _ q1138) q1142 q902 :); have q1144 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1114 q1129) (HeckeWeil.Money.stepLL _ _ _ q1136 q1143) :);
     have q1152 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1147 q1151 q900 :); have q1160 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1155 q1159 q894 :); have q1169 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1164 q1168 q890 :);
     have q1177 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1173 q1176 q889 :); have q1178 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1152 q1160) (HeckeWeil.Money.stepTL _ _ _ q1169 q1177) :);
     have q1193 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1184 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1190 q1192) q888 :); have q1214 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1210 (HeckeWeil.Money.payLeft _ _ _ q1209 _ q1213) q887 :);
     have q1226 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1217 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1223 q1225) q886 :); have q1241 := (fun (q914 : q71 ≤ q853) => have q1237 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q1222 _ q1227) q1236 q914 :); have q1238 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q1193 q1214) (HeckeWeil.Money.stepLL _ _ _ q1226 q1237) :);
     have q1239 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1103 q1144) (HeckeWeil.Money.stepTT _ _ _ q1178 q1238) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1072 q1239) :) :);
     (HeckeWeil.Money.refuteLe _ _ q1241 :)
   let q1244 := HeckeWeil.Money.NormLemma.qp 99 0 * q30
   have q1248 := fun (q1243 : 0 < q1244) => have q1247 := (fun (q1245 : q30 ≤ 0) => have q1246 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q30) q1245 :); (HeckeWeil.Money.absurdLe _ _ q1246 q1243 :) :);
     (HeckeWeil.Money.refuteLe _ _ q1247 :)
   let q1250 := HeckeWeil.Money.scale 1 q1244
   let q1252 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q89)
   let q1256 := HeckeWeil.Money.scale 100 q98 + HeckeWeil.Money.scale 100 q1252
   let q1257 := q136 + q1250 + q1256
   have q1258 := HeckeWeil.Money.payScale 1 100 q1257 (HeckeWeil.Money.scale 100 q30 + q1250 + q1256) q30 (@HeckeWeil.Money.payLeft 100 _ _ _ q30 (@HeckeWeil.Money.payLeft 100 q136 _ q1250 q30 (@HeckeWeil.Money.payLeaf 0 100 q30)))
   have q1259 := HeckeWeil.Money.payScale 1 1 q1257 (q136 + HeckeWeil.Money.scale 2 q1244 + q1256) q1244 (@HeckeWeil.Money.payLeft 1 _ _ q1256 q1244 (@HeckeWeil.Money.payRight 1 q1250 _ q136 q1244 (@HeckeWeil.Money.payLeaf 1 1 q1244)))
   have q1261 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 q1252) _ (HeckeWeil.Money.payLeaf 0 100 q98)
   have q1262 := HeckeWeil.Money.payRight _ _ _ (q136 + HeckeWeil.Money.scale 2 q1244) _ q1261
   have q1263 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q98) _ (HeckeWeil.Money.payLeaf 100 100 q1252)
   have q1264 := HeckeWeil.Money.payRight _ _ _ (q136 + HeckeWeil.Money.scale 2 q1244) _ q1263
   have q1267 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q30) _ (HeckeWeil.Money.payLeaf 1 1 q1244)
   have q1268 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 100 q30 + q1250 + q1256)
   have q1273 := fun (q1249 : q1250 = HeckeWeil.Money.scale 100 q30) (q1251 : q1252 = q98) (q1253 : q1252 ≤ q30) (q1254 : 0 < q98) => have q1260 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1258 q1259 (HeckeWeil.Money.flipEq _ _ q1249) :);
     have q1265 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1262 q1264 (HeckeWeil.Money.flipEq _ _ q1251) :); have q1266 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1264 (@HeckeWeil.Money.payLeft 100 _ _ _ q30
     (@HeckeWeil.Money.payLeft 100 q136 _ _ q30 (@HeckeWeil.Money.payLeaf 0 100 q30))) q1253 :); have q1272 := (fun (q1255 : q1244 ≤ 0) => have q1269 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q1256 _ q1267) q1268 q1255 :); have q1270 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ q98 (@HeckeWeil.Money.payZero 100 _)
     (@HeckeWeil.Money.payRight 100 _ q1256 _ q98 q1261) q1254) q1269 :); have q1271 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1260 q1265) (HeckeWeil.Money.stepLT _ _ _ q1266 q1270) :);
     (HeckeWeil.Money.crash _ q1271 :) :); (HeckeWeil.Money.refuteLe _ _ q1272 :)
   have q1274 := HeckeWeil.Money.NormLemma.ticomm q89 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1275 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q1276 := HeckeWeil.Money.DB.logPosLe _ _ q701 (HeckeWeil.Money.flipEq _ _ q704)
   have q1277 := HeckeWeil.Money.protectCut _ q1273 (HeckeWeil.Money.DB.mulScale 99 0 q30) (HeckeWeil.Money.DB.rpLog _ _ _ q1274 q1275) q1276 q379
   have q1278 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q30) 128 (HeckeWeil.Money.protectCut _ q1248 q1277)
   have q1282 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q1252) _ (HeckeWeil.Money.payLeaf 0 1 q98)
   have q1283 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q30) _ q1282
   have q1284 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q98) _ (HeckeWeil.Money.payLeaf 1 1 q1252)
   have q1285 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q30) _ q1284
   have q1290 := fun (q1279 : q1252 = q98) (q1280 : q1252 ≤ q30) => have q1286 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1283 q1285 (HeckeWeil.Money.flipEq _ _ q1279) :); have q1289 := (fun (q1281 : q30 < q98) =>
     have q1287 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q1252 q30 q1285 (@HeckeWeil.Money.payLeft 1 _ _ _ q30 (@HeckeWeil.Money.payLeaf 1 1 q30)) q1280) (@HeckeWeil.Money.payLt 0 _ _ _ q30 q98
     (@HeckeWeil.Money.payLeft 1 _ _ _ q30 (@HeckeWeil.Money.payLeaf 1 1 q30)) q1283 q1281) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1286 q1287) :) :); (HeckeWeil.Money.refuteLt _ _ q1289 :)
   have q1291 := HeckeWeil.Money.protectCut _ q1290 (HeckeWeil.Money.DB.rpLog _ _ _ q1274 q1275) q1276
   have q1292 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q98) _ _ _ (HeckeWeil.Money.Bridge.right q30) q379 q1291
   have q1293 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
   have q1294 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
   have q1295 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
   have q1296 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
   have q1297 := HeckeWeil.Money.NormLemma.tr _ _ _ q1294 (HeckeWeil.Money.NormLemma.tr _ _ _ q1295 q1296)
   have q1298 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) q1297
   have q1299 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1298) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
   have q1300 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q1299
   have q1301 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
   have q1302 := HeckeWeil.Money.NormLemma.tr _ _ _ q1293 (HeckeWeil.Money.NormLemma.tr _ _ _ q1300 q1301)
   have q1303 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) q1302
   have q1304 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q89) q1303
   have q1305 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q10) q1304
   have q1306 := HeckeWeil.Money.Translate.yes _ _ q1305 (ParamV.y_small u)
   have q1307 := HeckeWeil.Money.DB.logPosLe _ _ hg (HeckeWeil.Money.Translate.yes _ _ q283 hga)
   have q1314 := fun (q1309 : 0 < q56) (q1310 : 0 ≤ g) => have q1313 := (fun (q1311 : q55 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q1311 q1310) q1309 :); (HeckeWeil.Money.refuteLe _ _ q1313 :)
   have q1320 := HeckeWeil.Money.payLeaf 163262464 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118566400000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1320
   have q1322 := HeckeWeil.Money.payLeft _ _ _ q340 _ (HeckeWeil.Money.payRight _ _ _ q157 _ q1321)
   let q1323 := q762 + HeckeWeil.Money.scale 14196736 q51
   let q1324 := q767 + (q1323 + q758)
   have q1325 := HeckeWeil.Money.payLeft _ _ _ q392 _ (HeckeWeil.Money.payLeft _ _ _ q1324 _ q1322)
   let q1326 := q157 + (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163262464 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q340 + q1324 + q392
   have q1327 := HeckeWeil.Money.payScale 20906948623622459195189735880607838911856639999846400000000000000000000000000000000000000000000000000000000020906948623622459195189735880607838911856640 10000 q1326 (q395 + q1324 + q392) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q1325
   have q1328 := HeckeWeil.Money.payLeaf 144926967858950887141055249124373539336990228480 144926967858950887141055249124373539336990228478935244800000000000000000000000000000000000000000000000000000144926967858950887141055249124373539336990228480 1
   have q1329 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163262464 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q136 _ q1328)
   have q1330 := HeckeWeil.Money.payLeft _ _ _ q1324 _ (HeckeWeil.Money.payLeft _ _ _ q340 _ q1329)
   let q1331 := HeckeWeil.Money.scale 144926967858950887141055249124373539336990228478935244800000000000000000000000000000000000000000000000000000289853935717901774282110498248747078673980456960 1 + q136
   let q1332 := q1331 + (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 163262464 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1333 := q1332 + q340 + q1324
   have q1334 := HeckeWeil.Money.payScale 20906948623622459195189735880607838911856639999846400000000000000000000000000000000000000000000000000000000020906948623622459195189735880607838911856640 6932 q1326 (q1333 + q392) 1
     (HeckeWeil.Money.payLeft _ _ _ q392 _ q1330)
   have q1335 := HeckeWeil.Money.payLt _ _ _ _ _ _ q1327 q1334 HeckeWeil.Money.LogConst.upper
   have q1336 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ (@HeckeWeil.Money.payLeft 14492696785895088714105524912437353933699022847893524480 q97 q172 q383 _
     (@HeckeWeil.Money.payRight 14492696785895088714105524912437353933699022847893524480 _ _ q96 _
     (@HeckeWeil.Money.payLeaf 14492696785895088714105524912437353933699022847893524480 14492696785895088714105524912437353933699022847893524480 _)))
   have q1337 := HeckeWeil.Money.payRight _ _ _ q1333 _ (HeckeWeil.Money.payRight _ _ _ q391 _ q1336)
   have q1338 := HeckeWeil.Money.payRight _ _ _ q1332 _ (@HeckeWeil.Money.payRight 14492696785895088714105524912437353933699022847893524480 q111 _ q248 q33
     (@HeckeWeil.Money.payLeft 14492696785895088714105524912437353933699022847893524480 q110 _ q37 q33
     (@HeckeWeil.Money.payLeaf 14492696785895088714105524912437353933699022848106475520 14492696785895088714105524912437353933699022847893524480 q33)))
   let q1339 := q97 + q383 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   let q1340 := q391 + q1339
   have q1341 := HeckeWeil.Money.payLeft _ _ _ q1340 _ (HeckeWeil.Money.payLeft _ _ _ q1324 _ q1338)
   have q1342 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1337 q1341 (@HeckeWeil.Money.DB.logPosLe _ q10 (@Real.exp_pos _) q349)
   let q1343 := q1332 + (q248 + (HeckeWeil.Money.scale 28985393571790177428211049824874707867398045696000000000 q33 + q37))
   have q1344 := HeckeWeil.Money.payRight _ _ _ q1343 _ (@HeckeWeil.Money.payRight 7098368 _ _ q767 _ (@HeckeWeil.Money.payRight 7098368 _ q758 q1323 _ q747))
   have q1345 := HeckeWeil.Money.payLeft _ _ _ q252 _ (HeckeWeil.Money.payLeaf 0 7098368 q85)
   have q1346 := HeckeWeil.Money.payRight _ _ _ q390 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q1345)
   let q1347 := q58 + (q746 + HeckeWeil.Money.scale 7098368 (Real.log g))
   let q1348 := q1323 + q1347
   let q1349 := q767 + q1348
   have q1350 := HeckeWeil.Money.payRight _ _ _ (q1343 + q1349) _ (HeckeWeil.Money.payLeft _ _ _ q1339 _ q1346)
   have q1351 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1340 _ q1344) q1350 q1307
   have q1352 := HeckeWeil.Money.payRight _ _ _ q1332 _ (@HeckeWeil.Money.payRight 14492696785895088714105524912437353933699022848000000000 q38 _ q248 q33
     (@HeckeWeil.Money.payLeft 14492696785895088714105524912437353933699022848000000000 _ _ q37 q33
     (@HeckeWeil.Money.payLeaf 14492696785895088714105524912437353933699022848000000000 14492696785895088714105524912437353933699022848000000000 q33)))
   have q1353 := HeckeWeil.Money.payLeft _ _ _ (q390 + (q83 + q253) + q1339) _ (HeckeWeil.Money.payLeft _ _ _ q1349 _ q1352)
   have q1354 := HeckeWeil.Money.payRight _ _ _ q83 _ (@HeckeWeil.Money.payRight 14492696785895088714105524912437353933699022848000000000 q252 _ q86 q90
     (@HeckeWeil.Money.payRight 14492696785895088714105524912437353933699022848000000000 q251 q91 q88 q90 (@HeckeWeil.Money.payLeaf 0 14492696785895088714105524912437353933699022848000000000 q90)))
   have q1355 := HeckeWeil.Money.payLeft _ _ _ q1339 _ (HeckeWeil.Money.payRight _ _ _ q390 _ q1354)
   let q1356 := q1332 + (q248 + q38)
   have q1357 := HeckeWeil.Money.payRight _ _ _ (q1356 + q1349) _ q1355
   have q1358 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1353 q1357 (HeckeWeil.Money.DB.logPosLe _ _ q350 q1306)
   have q1359 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q1335 q1342) (HeckeWeil.Money.stepLL _ _ _ q1351 q1358)
   have q1360 := HeckeWeil.Money.payLeft _ _ _ q1348 _ (@HeckeWeil.Money.payLeft 7098368 q44 _ q48 q42 (@HeckeWeil.Money.payLeft 7098368 q43 q359 _ q42 (HeckeWeil.Money.payLeaf 7098368 7098368 q42)))
   have q1361 := HeckeWeil.Money.payLeft _ _ _ (q390 + q93 + q1339) _ (HeckeWeil.Money.payRight _ _ _ q1356 _ q1360)
   have q1362 := HeckeWeil.Money.payLeft _ _ _ q93 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q332 q68 (@HeckeWeil.Money.payRight 7098368 q301 q69 q389 q68 (@HeckeWeil.Money.payLeaf 0 7098368 q68)))
   let q1363 := q49 + q1348
   let q1364 := q1356 + q1363
   have q1365 := HeckeWeil.Money.payRight _ _ _ q1364 _ (HeckeWeil.Money.payLeft _ _ _ q1339 _ q1362)
   have q1367 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _
     (@HeckeWeil.Money.payRight 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981513490632431560150755770221761891814646296234689 _ q383 q97 _
     (@HeckeWeil.Money.payLeft 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981513490632431560150755770221761891814646296234689 _ _ q382 _
     (@HeckeWeil.Money.payLeaf 0 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981513490632431560150755770221761891814646296234689 _)))
   let q1368 := q389 + q69
   let q1369 := q1368 + q332
   let q1370 := q1369 + q93
   have q1371 := HeckeWeil.Money.payRight _ _ _ q1364 _ (HeckeWeil.Money.payRight _ _ _ q1370 _ q1367)
   have q1372 := HeckeWeil.Money.payRight _ _ _ q1332 _
     (@HeckeWeil.Money.payLeft 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981513490632431560150755770221761891814646296234689 q248 _ q38 _
     (@HeckeWeil.Money.payLeft 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981513490632431560150755770221761891814646296234689 _ _ q115 _
     (@HeckeWeil.Money.payLeaf 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981803344568149461925037880720010638893320276691649 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981513490632431560150755770221761891814646296234689 _)))
   have q1373 := HeckeWeil.Money.payLeft _ _ _ (q1370 + (q97 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q382) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) _
     (HeckeWeil.Money.payLeft _ _ _ q1363 _ q1372)
   have q1374 := HeckeWeil.Money.payLt _ _ _ _ _ _ q1371 q1373 q699
   have q1375 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q365
   have q1376 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ (HeckeWeil.Money.payRight _ _ _ q97 _ q1375)
   let q1377 := q1332 + (HeckeWeil.Money.scale 418138972472449183903794717612156778237132799996927999999999999999999999999999999999999999999999999999999963316835200581022075793650941772530707966572926338 (Real.log 1) + q115 + q38) + q1363
   have q1378 := HeckeWeil.Money.payRight _ _ _ q1377 _ (HeckeWeil.Money.payRight _ _ _ q1370 _ q1376)
   have q1379 := HeckeWeil.Money.payRight _ _ _ q83 _ (@HeckeWeil.Money.payRight 144926967858950887141055249124373539336990228480 _ _ q86 q87 (@HeckeWeil.Money.payLeft 144926967858950887141055249124373539336990228480 q88 _ q91 q87
     (@HeckeWeil.Money.payLeaf 144926967858950887141055249124373539336990228480 144926967858950887141055249124373539336990228480 q87)))
   let q1380 := q97 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q100) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368
     (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   have q1381 := HeckeWeil.Money.payLeft _ _ _ q1380 _ (HeckeWeil.Money.payRight _ _ _ q1369 _ q1379)
   have q1382 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1378 (HeckeWeil.Money.payRight _ _ _ q1377 _ q1381) q1292
   have q1383 := HeckeWeil.Money.payRight _ _ _ q1332 _
     (@HeckeWeil.Money.payLeft 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981658417600290511037896825470886265353983286463169 q116 _ q38 _
     (@HeckeWeil.Money.payLeft 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981658417600290511037896825470886265353983286463169 _ _ q115 _
     (@HeckeWeil.Money.payLeaf 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981658417600290511037896825470886265353983286463169 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981658417600290511037896825470886265353983286463169 _)))
   let q1384 := q1369 + (q83 + (q86 + (HeckeWeil.Money.scale 289853935717901774282110498248747078673980456960 q87 + q91)))
   let q1385 := q1384 + q1380
   have q1386 := HeckeWeil.Money.payLeft _ _ _ q1385 _ (HeckeWeil.Money.payLeft _ _ _ q1363 _ q1383)
   let q1387 := q116 + q38
   have q1388 := HeckeWeil.Money.payLeaf 163262464 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981658417600290511037896825470886265353983286463169 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1389 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1388
   have q1390 := HeckeWeil.Money.payLeft _ _ _ q1387 _ (HeckeWeil.Money.payRight _ _ _ q1331 _ q1389)
   have q1391 := HeckeWeil.Money.payLeft _ _ _ q1385 _ (HeckeWeil.Money.payLeft _ _ _ q1363 _ q1390)
   let q1392 := q1331 + (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981658417600290511037896825470886265353983449725633
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1387 + q1363
   have q1393 := HeckeWeil.Money.payScale 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981658417600290511037896825470886265353983286463169 1 (q1332 + q1387 + q1363 + q1385)
     (q1392 + q1385) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1391
   have q1394 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _
     (@HeckeWeil.Money.payRight 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981658417600290511037896825470886265353983286463169 _ q101 q97 _
     (@HeckeWeil.Money.payLeft 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981658417600290511037896825470886265353983286463169 _ _ q100 _
     (@HeckeWeil.Money.payLeaf 0 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981658417600290511037896825470886265353983286463169 _)))
   have q1395 := HeckeWeil.Money.payRight _ _ _ q1392 _ (HeckeWeil.Money.payRight _ _ _ q1384 _ q1394)
   have q1396 := HeckeWeil.Money.payLt _ _ _ _ _ _ q1386 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1393 q1395) q688
   have q1398 := HeckeWeil.Money.payLeaf 144926967858950887141055249124373539336990228478935244800000000000000000000000000000000000000000000000000000144926967858950887141055249124373539336990228480 144926967858950887141055249124373539336990228480 1
   have q1399 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118198971073
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q136 _ q1398)
   have q1400 := HeckeWeil.Money.payLeft _ _ _ q1363 _ (HeckeWeil.Money.payLeft _ _ _ q1387 _ q1399)
   let q1401 := q102 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368
     (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   let q1402 := q1384 + q1401
   have q1403 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 144926967858950887141055249124373539336990228480 _ _ _ q87 (@HeckeWeil.Money.payLeft 144926967858950887141055249124373539336990228480 q1370 q1384 _ q87
     (HeckeWeil.Money.payRight _ _ _ q1369 _ q1379))) (HeckeWeil.Money.payLeft _ _ _ q1402 _ q1400)
   have q1404 := HeckeWeil.Money.payLeaf 209069486236224591951897358806078389118566399998463999999999999999999999999999999999999999999999999999999981658417600290511037896825470886265353983449725633 18550651885945713554055071887919813035134749245440
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1405 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1404
   have q1406 := HeckeWeil.Money.payLeft _ _ _ q1387 _ (HeckeWeil.Money.payRight _ _ _ q1331 _ q1405)
   have q1407 := HeckeWeil.Money.payLeft _ _ _ q1402 _ (HeckeWeil.Money.payLeft _ _ _ q1363 _ q1406)
   let q1408 := q1392 + q1402
   have q1409 := HeckeWeil.Money.payScale 144926967858950887141055249124373539336990228480 128 q1408 (q1331 + (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118198971073
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1387 + q1363 + q1402) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1407
   have q1410 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1403 (HeckeWeil.Money.payNeg _ _ _ _ q1409)
   let q1411 := q1370 + q1401
   have q1412 := HeckeWeil.Money.payScale 425902080 340282366920938463463374607431768211456 (q137 + (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118198971073
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1387 + q1363 + q1411) q1408 q843 q1410
   have q1413 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118198971073
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q131
   have q1414 := HeckeWeil.Money.payLeft _ _ _ q1363 _ (HeckeWeil.Money.payLeft _ _ _ q1387 _ q1413)
   have q1415 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1412 (HeckeWeil.Money.payLeft _ _ _ q1411 _ q1414) q1278
   have q1416 := HeckeWeil.Money.payRight _ _ _ q1368 _ (@HeckeWeil.Money.payLeft 7098368 q72 _ q75 q71 (@HeckeWeil.Money.payLeaf 7098368 7098368 q71))
   have q1417 := HeckeWeil.Money.payLeft _ _ _ q1401 _ (HeckeWeil.Money.payLeft _ _ _ q93 _ q1416)
   let q1418 := q31 + (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118198971073
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1387 + q1363
   have q1419 := HeckeWeil.Money.payLeaf 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118198971073 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1420 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1419
   have q1421 := HeckeWeil.Money.payLeft _ _ _ q1387 _ (HeckeWeil.Money.payRight _ _ _ q31 _ q1420)
   let q1422 := q1368 + q76 + q93 + q1401
   have q1423 := HeckeWeil.Money.payLeft _ _ _ q1422 _ (HeckeWeil.Money.payLeft _ _ _ q1363 _ q1421)
   let q1424 := q31 + (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118206069441
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1387
   let q1425 := q1424 + q1363
   have q1426 := HeckeWeil.Money.payScale 7098368 1 (q1418 + q1422) (q1425 + q1422) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1423
   have q1427 := HeckeWeil.Money.payLeft _ _ _ q69 _ (HeckeWeil.Money.payLeaf 0 7098368 q64)
   have q1428 := HeckeWeil.Money.payLeft _ _ _ q93 _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q1427)
   have q1429 := HeckeWeil.Money.payRight _ _ _ q1425 _ (HeckeWeil.Money.payLeft _ _ _ q1401 _ q1428)
   have q1431 := HeckeWeil.Money.payLeft _ _ _ q1347 _ (@HeckeWeil.Money.payRight 7098368 _ _ q762 q51 (@HeckeWeil.Money.payLeaf 7098368 7098368 q51))
   have q1432 := HeckeWeil.Money.payRight _ _ _ q1424 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q1431)
   have q1433 := HeckeWeil.Money.payLeft _ _ _ (q94 + q1401) _ q1432
   have q1434 := HeckeWeil.Money.payRight _ _ _ (q1424 + (q49 + (q763 + q1347))) _ (@HeckeWeil.Money.payRight 7098368 q1401 _ q94 _ (@HeckeWeil.Money.payRight 7098368 _ _ q102 _ (@HeckeWeil.Money.payLeft 7098368 _ _ _ _ q179)))
   have q1440 := fun (q1435 : 0 < q50) (q1436 : 0 ≤ s) => have q1439 := (fun (q1437 : q26 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q1436 q1437) q1435 :); (HeckeWeil.Money.refuteLe _ _ q1439 :)
   have q1442 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 20)
   have q1443 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 20
   have q1444 := HeckeWeil.Money.NormLemma.qp_pow 9 0 21 999999999999999999999 0 rfl
   have q1445 := HeckeWeil.Money.NormLemma.tr _ _ _ q1442 (HeckeWeil.Money.NormLemma.tr _ _ _ q1443 q1444)
   have q1446 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 21) q1445
   have q1447 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q1446
   have q1448 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)
   have q1449 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 21) (HeckeWeil.Money.NormLemma.tr _ _ _ q1447 q1448)
   have q1450 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q26) q1449
   let q1453 := q94 + (q102 + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) + (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))
   have q1454 := HeckeWeil.Money.payLeft _ _ _ q1453 _ (@HeckeWeil.Money.payRight 7098368 _ _ q1424 q59 (@HeckeWeil.Money.payRight 7098368 _ _ q49 q59 (@HeckeWeil.Money.payRight 7098368 q60 q1347 q763 q59
     (HeckeWeil.Money.payRight _ _ _ q58 _ q742))))
   have q1455 := HeckeWeil.Money.payLeaf 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118206069441 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1456 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1455
   have q1457 := HeckeWeil.Money.payLeft _ _ _ q1387 _ (HeckeWeil.Money.payRight _ _ _ q31 _ q1456)
   let q1458 := q49 + (q763 + q60)
   have q1459 := HeckeWeil.Money.payLeft _ _ _ q1453 _ (HeckeWeil.Money.payLeft _ _ _ q1458 _ q1457)
   let q1460 := q31 + (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118220266177
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1387
   have q1461 := HeckeWeil.Money.payScale 7098368 2 (q1424 + q1458 + q1453) (q1460 + q1458 + q1453) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1459
   have q1462 := HeckeWeil.Money.payRight _ _ _ q1460 _ (@HeckeWeil.Money.payRight 7098368 _ q61 q49 _ (@HeckeWeil.Money.payLeft 7098368 q763 q52 q60 _ q759))
   have q1463 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1461 (HeckeWeil.Money.payLeft _ _ _ q1453 _ q1462)
   let q1471 := q796 + HeckeWeil.Money.scale 2 q54
   let q1472 := HeckeWeil.Money.scale 2 q55 + q778
   let q1473 := q1471 + q1472
   have q1474 := HeckeWeil.Money.payLeft _ _ _ q1473 _ (@HeckeWeil.Money.payRight 2 _ _ q785 q53 (@HeckeWeil.Money.payRight 2 q786 _ q800 q53 (@HeckeWeil.Money.payLeaf 0 2 q53)))
   let q1475 := HeckeWeil.Money.scale 4 q21
   have q1476 := HeckeWeil.Money.payRight _ _ _ q1475 _ (@HeckeWeil.Money.payLeft 2 q800 _ q786 q50 (@HeckeWeil.Money.payLeaf 4 2 q50))
   have q1477 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ q1473 q21 (@HeckeWeil.Money.payLeft 2 q785 _ _ q21 (@HeckeWeil.Money.payLeaf 2 2 q21))) (HeckeWeil.Money.payLeft _ _ _ q1473 _ q1476)
   have q1479 := HeckeWeil.Money.payLeft _ _ _ q1472 _ (@HeckeWeil.Money.payRight 2 q793 _ q796 q54 (@HeckeWeil.Money.payLeaf 0 2 q54))
   let q1480 := q1475 + (HeckeWeil.Money.scale 6 q50 + q786)
   have q1481 := HeckeWeil.Money.payRight _ _ _ q1480 _ (@HeckeWeil.Money.payLeft 2 q797 _ q1472 q24 (@HeckeWeil.Money.payLeft 2 q796 _ q793 q24 (@HeckeWeil.Money.payLeaf 2 2 q24)))
   let q1482 := HeckeWeil.Money.scale 4 q24 + q793
   have q1483 := HeckeWeil.Money.payLeft _ _ _ (q1482 + q1472) _ (@HeckeWeil.Money.payRight 2 _ _ q1475 q50 (@HeckeWeil.Money.payLeft 2 _ _ q786 q50 (@HeckeWeil.Money.payLeaf 6 2 q50)))
   have q1485 := HeckeWeil.Money.payRight _ _ _ q1482 _ (@HeckeWeil.Money.payLeft 2 q803 _ q778 q55 (@HeckeWeil.Money.payLeaf 0 2 q55))
   have q1486 := HeckeWeil.Money.payRight _ _ _ (q1475 + (HeckeWeil.Money.scale 8 q50 + q786)) _ q1485
   have q1487 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8 q50) _ (HeckeWeil.Money.payLeaf 0 2 q53)
   have q1488 := HeckeWeil.Money.payLeft _ _ _ (q1482 + q804) _ (HeckeWeil.Money.payRight _ _ _ q1475 _ q1487)
   let q1489 := HeckeWeil.Money.scale 2 q53
   let q1490 := HeckeWeil.Money.scale 8 q50 + q1489
   have q1491 := HeckeWeil.Money.payRight _ _ _ (q1475 + q1490) _ (@HeckeWeil.Money.payLeft 2 q1482 _ q804 q54 (@HeckeWeil.Money.payRight 2 q793 _ _ q54 (@HeckeWeil.Money.payLeaf 0 2 q54)))
   let q1494 := q785 + q1490
   have q1495 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q24 + HeckeWeil.Money.scale 2 q54) _ (@HeckeWeil.Money.payRight 2 q778 _ q803 q774 (@HeckeWeil.Money.payLeaf 4 2 q774))
   have q1497 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q54) _ (HeckeWeil.Money.payLeaf 2 2 q24)
   have q1498 := HeckeWeil.Money.payLeft _ _ _ (q803 + HeckeWeil.Money.scale 6 q774) _ q1497
   have q1499 := HeckeWeil.Money.payRight _ _ _ q1494 _ (@HeckeWeil.Money.payRight 2 _ q818 q1471 q774 (@HeckeWeil.Money.payRight 2 _ _ q803 q774 (@HeckeWeil.Money.payLeaf 6 2 q774)))
   have q1501 := HeckeWeil.Money.payRight _ _ _ q1471 _ (@HeckeWeil.Money.payRight 4 q778 _ q803 q774 (@HeckeWeil.Money.payLeaf 4 4 q774))
   have q1502 := HeckeWeil.Money.payScale 1 4 (q1494 + (q1471 + q804)) (q1494 + (q1471 + q818)) q774 (HeckeWeil.Money.payRight _ _ _ q1494 _ q1501)
   have q1503 := HeckeWeil.Money.payRight _ _ _ q1471 _ (@HeckeWeil.Money.payLeft 1 q803 _ q778 q55 (@HeckeWeil.Money.payLeaf 0 1 q55))
   let q1505 := q1471 + q781
   have q1506 := HeckeWeil.Money.payLeft _ _ _ q1505 _ (@HeckeWeil.Money.payRight 4 _ q1490 q785 q50 (@HeckeWeil.Money.payLeft 4 q800 _ q1489 q50 (@HeckeWeil.Money.payLeaf 4 4 q50)))
   let q1507 := q785 + (q800 + q1489)
   have q1508 := HeckeWeil.Money.payScale 1 4 (q1507 + q1505) (q1494 + q1505) q50 q1506
   have q1509 := HeckeWeil.Money.payRight _ _ _ q1471 _ (@HeckeWeil.Money.payLeft 1 _ _ q778 q55 (@HeckeWeil.Money.payLeaf 1 1 q55))
   have q1514 := fun (q1464 : q53 = q53) (q1465 : q54 = q54) (q1466 : q55 = q55) (q1467 : q21 ≤ q774) (q1468 : q24 ≤ q774) (q1469 : q778 < q55) => have q1478 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1474 q1477
     (HeckeWeil.Money.weakenEq _ _ q1464) :); have q1484 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1480 _ q1479) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1481 q1483) (HeckeWeil.Money.weakenEq _ _ q1465) :);
     have q1492 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1486 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1488 q1491) (HeckeWeil.Money.weakenEq _ _ q1466) :); have q1493 := (HeckeWeil.Money.stepLL _ _ _ q1478
     (HeckeWeil.Money.stepLL _ _ _ q1484 q1492) :); have q1496 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ _ q21 (@HeckeWeil.Money.payLeft 2 q785 q1475 q1490 q21 (@HeckeWeil.Money.payLeaf 2 2 q21)))
     (HeckeWeil.Money.payRight _ _ _ q1494 _ q1495) q1467 :); have q1500 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1494 _ q1498) q1499 q1468 :); have q1504 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1502
     (HeckeWeil.Money.payRight _ _ _ q1494 _ q1503) q1469 :); have q1513 := (fun (q1470 : q800 < q55) => have q1510 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1508 (HeckeWeil.Money.payRight _ _ _ q1507 _ q1509) q1470 :);
     have q1511 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1496 q1500) (HeckeWeil.Money.stepTT _ _ _ q1504 q1510) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1493 q1511) :) :);
     (HeckeWeil.Money.refuteLt _ _ q1513 :)
   have q1518 := HeckeWeil.Money.payLeaf 149065728 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q1519 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ q1518
   have q1520 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q1519
   have q1521 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ q1520
   have q1522 := HeckeWeil.Money.payRight _ _ _ q94 _ (HeckeWeil.Money.payRight _ _ _ q102 _ q1521)
   let q1523 := q1460 + q62
   let q1524 := q1523 + q104
   have q1525 := HeckeWeil.Money.payScale 36393 4096 q1524 (q1523 + q1453) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q1523 _ q1522)
   have q1526 := HeckeWeil.Money.payLeaf 209069486236224591951897358806078389118566399998464000000000000000000000000000000000000000000000000000000000209069486236224591951897358806078389118220266177 346133823 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1527 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14492696785895088714105524912437353933699022847893524480
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1526
   have q1528 := HeckeWeil.Money.payLeft _ _ _ q1387 _ (HeckeWeil.Money.payRight _ _ _ q31 _ q1527)
   have q1529 := HeckeWeil.Money.payLeft _ _ _ q104 _ (HeckeWeil.Money.payLeft _ _ _ q62 _ q1528)
   have q1530 := HeckeWeil.Money.payScale 36393 9511 q1524 (q32 + q1387 + q62 + q104) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1529
   have q1531 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
   have q1532 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1525 q1530 q1531
   have q1537 := fun (q28 : ¬(2 * g * (q21 + q26 * s + (q24 + q26 * s)) + q16) / (a * ParamV.P u) ≤ s / q11) => have q327 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q320 q326) q28 :);
     have q328 := (HeckeWeil.Money.stepLT _ _ _ q309 (HeckeWeil.Money.refuteLe _ _ q327) :); have q329 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q328) :); have q355 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q300 q305 q329) q354 :); have q356 := (HeckeWeil.Money.stepLL _ _ _ q287 (HeckeWeil.Money.stepLL _ _ _ q297 q355) :); have q357 := (HeckeWeil.Money.stepLL _ _ _ q177
     (HeckeWeil.Money.stepLL _ _ _ q245 q356) :); have q709 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q352 hs) (HeckeWeil.Money.refuteLe _ _ q327) :); have q720 := (HeckeWeil.Money.protectCut _ q675 q688 q699 q708
     (HeckeWeil.Money.DB.mulLogP _ _ q707) q709 q353 (HeckeWeil.Money.DB.mulLogP _ _ q328) (HeckeWeil.Money.DB.mulLogP _ _ q717) q718 (@HeckeWeil.Money.DB.logPosLe _ q10 (@Real.exp_pos _) q349) HeckeWeil.Money.LogConst.upper
     (@Real.log_exp _) q719 (Real.log_inv q410) (HeckeWeil.Money.DB.powLog q10 20) (Real.log_inv q45) (Real.log_inv q34) (HeckeWeil.Money.DB.powLog q10 15) :); have q721 := (HeckeWeil.Money.protectCut _ q444 q720
     (HeckeWeil.Money.protectCut _ q402 q328 q408) :); have q737 := (HeckeWeil.Money.protectCut _ q436 q721 q736 (HeckeWeil.Money.NormLemma.rr q66) :); have q738 := (HeckeWeil.Money.Bridge.pay _ _ _
     (HeckeWeil.Money.Bridge.right q66) _ q417 _ (@HeckeWeil.Money.Bridge.dyadic _ q63 q64 (@HeckeWeil.Money.Bridge.right q63) 1) (HeckeWeil.Money.protectCut _ q402 q328 q408) (HeckeWeil.Money.relax _ _ q737) :);
     have q739 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q738) :); have q740 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q385 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q393 q396) q739 :);
     have q741 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q364 q368 q380) q740 :); have q756 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q755 q738) :);
     have q757 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q396 q750 (HeckeWeil.Money.weakenEq _ _ q756) :); have q1308 := (HeckeWeil.Money.protectCut _ q885 (HeckeWeil.Money.protectCut _ q1242) q756 (HeckeWeil.Money.DB.mulLogP _ _ q738)
     (@HeckeWeil.Money.Bridge.cmpLe _ q66 q71 (HeckeWeil.Money.Bridge.right q66) _ q417 q853 (@HeckeWeil.Money.Bridge.dyadic _ q63 q64 (@HeckeWeil.Money.Bridge.right q63) 1) (HeckeWeil.Money.protectCut _ q402 q328 q408)
     (HeckeWeil.Money.relax _ _ q737)) q1278 q688 q1292 q699 (HeckeWeil.Money.DB.mulLogP _ _ q379) q709 q353 (HeckeWeil.Money.DB.mulLogP _ _ q833) (HeckeWeil.Money.DB.mulLogP _ _ q328) q296 (HeckeWeil.Money.DB.mulLogP _ _ q284)
     (HeckeWeil.Money.DB.logPosLe _ _ q350 q1306) (HeckeWeil.Money.DB.rpQ _ 0 99999999 q261) q1307 (@HeckeWeil.Money.DB.logPosLe _ q10 (@Real.exp_pos _) q349) HeckeWeil.Money.LogConst.upper Real.log_one (@Real.log_exp _) q719
     (Real.log_inv q73) (HeckeWeil.Money.DB.powLog q29 60) (HeckeWeil.Money.DB.powLog q29 52) (Real.log_inv q45) (Real.log_inv q34) (HeckeWeil.Money.DB.powLog q10 15) :); have q1315 := (HeckeWeil.Money.protectCut _ q1314
     (HeckeWeil.Money.protectCut _ q755 q738) (HeckeWeil.Money.relax _ _ hg) :); have q1316 := (HeckeWeil.Money.protectCut _ q828 (HeckeWeil.Money.NormLemma.rr q53) (HeckeWeil.Money.NormLemma.rr q54) (HeckeWeil.Money.NormLemma.rr q55) q832
     (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le q24 _ q24 q774 (HeckeWeil.Money.NormLemma.rr q24) q830) (@And.right _ _ hc)) q833 (HeckeWeil.Money.protectCut _ q841 q1308 q1315) :);
     have q1317 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q1316) :); have q1318 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q761 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q766 q769) q1317 :);
     have q1319 := (HeckeWeil.Money.stepLL _ _ _ q741 (HeckeWeil.Money.stepLL _ _ _ q757 q1318) :); have q1366 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1361 q1365 q709 :); have q1397 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepTT _ _ _ q1366 q1374) (HeckeWeil.Money.stepLT _ _ _ q1382 q1396) :); have q1430 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1418 _ q1417) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1426 q1429)
     (@HeckeWeil.Money.Bridge.cmpLt _ q66 q71 (HeckeWeil.Money.Bridge.right q66) _ q417 q853 (@HeckeWeil.Money.Bridge.dyadic _ q63 q64 (@HeckeWeil.Money.Bridge.right q63) 1) (HeckeWeil.Money.protectCut _ q402 q328 q408) q737) :);
     have q1441 := (HeckeWeil.Money.protectCut _ q1440 q1316 (HeckeWeil.Money.relax _ _ hs) :); have q1451 := (HeckeWeil.Money.DB.logPosLe _ _ q1441 (HeckeWeil.Money.Translate.yes _ _ q1450 hi) :);
     have q1452 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1433 q1434 q1451 :); have q1515 := (HeckeWeil.Money.protectCut _ q1514 (HeckeWeil.Money.NormLemma.rr q53) (HeckeWeil.Money.NormLemma.rr q54) (HeckeWeil.Money.NormLemma.rr q55) q832
     (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le q24 _ q24 q774 (HeckeWeil.Money.NormLemma.rr q24) q830) (@And.right _ _ hc)) (HeckeWeil.Money.protectCut _ q841 q1308 q1315) :);
     have q1516 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q55) _ q800 _ (@HeckeWeil.Money.Bridge.dyadic _ q50 _ (@HeckeWeil.Money.Bridge.right q50) 2) q1315 q1515 :);
     have q1517 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1454 q1463 q1516 :); have q1533 := (HeckeWeil.Money.stepLL _ _ _ q1452 (HeckeWeil.Money.stepLL _ _ _ q1517 q1532) :); have q1534 := (HeckeWeil.Money.stepTL _ _ _
     (HeckeWeil.Money.stepLT _ _ _ q1415 q1430) q1533 :); have q1535 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1319 q1359) (HeckeWeil.Money.stepTT _ _ _ q1397 q1534) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q357 q1535) :)
   have q1538 := Eq.mpr (id q27) (Classical.byContradiction q1537)
   have q1539 := Eq.mpr (id q20) (Eq.mpr (id q22) (Eq.mpr (id q25) q1538))
   have q1540 := Eq.mpr (id q15) (Eq.mpr (id q18) (Eq.mpr (id q19) q1539))
   have q1541 := @id (∫ (t : ℝ), proxyV u s g a (c₀ t) (c t) (D t) ∂q12 ≤ s / q11) (Eq.mpr (id q14) q1540)
   exact @And.intro (IntegrableOn (fun t => proxyV u s g a (c₀ t) (c t) (D t)) I volume) _ (Integrable.div_const q9 (a * ParamV.P u)) q1541)

variable {n k : ℕ} {s : ℝ}

/-- Comparison before crossing, in raw units s. -/
def AheadV (v s z : ℝ) (c : Step n k → Bool → ℝ) :=
  v * s ≤ n * z - width * ∑ i, ∑ b, c i b

lemma aheadV {u : ParamV} (hm : MeasurableSet I) (hi : volume.real I ≤ 1e21)
    (hd : DimensionsV u n k) (hs : 0 < s)
    {z : ℝ → ℝ} (zi : IntegrableOn z I volume)
    (hz : s / (u.Y : ℝ) ^ 7 ≤ ∫ t in I, z t)
    {c : Step n k → Bool → ℝ → ℝ}
    (hc : ∀ i b, SmallIntegral I (c i b) (s / (u.Y : ℝ) ^ 15)) :
    ∃ t ∈ I, AheadV (targetV u) s (z t) (fun i b => c i b t) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := targetV u
   have q5 := @IsTopologicalRing.toIsSemitopologicalRing _ _ _ instIsTopologicalRingReal
   have q6 := @IsSemitopologicalRing.toIsSemitopologicalSemiring _ _ _ q5
   have q7 := @IsSemitopologicalSemiring.toContinuousAdd _ _ _ q6
   have q11 := fun (q3 : Step n k) (q4 : q3 ∈ Finset.univ) => have q10 := (fun (q8 : Bool) (q9 : q8 ∈ Finset.univ) => And.left (hc q3 q8) :); (@integrable_finsetSum _ _ _ _ _ _ q7 _ _ _ q10 :)
   let q12 := ∫ (a : ℝ) in I, z a
   let q13 := Measure.real volume I
   let q14 := q13 * (q2 * s)
   have q15 := @congrArg _ Prop _ _ (fun _a => Nat.cast n * q12 ≤ q14 + width * _a) (integral_finsetSum _ q11)
   have q16 := @integrable_const _ ℝ _ _ Real.normedAddCommGroup qi1 (q2 * s)
   have q17 := Integrable.const_mul (@integrable_finsetSum ℝ _ _ ℝ _ _ q7 _ _ _ q11) width
   have q18 := @congrArg _ Prop _ _ (fun _a => Nat.cast n * q12 ≤ _a) (integral_add q16 q17)
   have q19 := @IsStrictOrderedRing.toIsStrictOrderedModule _ _ _ Real.instIsStrictOrderedRing
   have q20 := @IsStrictOrderedModule.toIsOrderedModule _ _ _ _ _ _ _ q19
   have q21 := @HasSolidNorm.orderClosedTopology _ _ _ instHasSolidNormReal Real.instIsOrderedAddMonoid
   have q22 := Integrable.const_mul (IntegrableOn.integrable zi) (Nat.cast n)
   have q23 := @IsTopologicalRing.toIsSemitopologicalRing _ _ _ instIsTopologicalRingReal
   have q24 := @IsSemitopologicalRing.toIsSemitopologicalSemiring _ _ _ q23
   have q25 := @IsSemitopologicalSemiring.toContinuousAdd _ _ _ q24
   have q30 := @Mathlib.Tactic.Push.not_exists ℝ (fun t => t ∈ I ∧ AheadV q2 s (z t) fun i b => c i b t)
   have q33 := fun (q31 : ℝ) => Mathlib.Tactic.Push.not_and_eq (q31 ∈ I) (AheadV q2 s (z q31) fun i b => c i b q31)
   have q41 := @integral_const_mul ℝ Real.measureSpace.toMeasurableSpace (Measure.restrict volume I) ℝ Real.instRCLike (Nat.cast n) z
   have q42 := @congrArg _ Prop _ _ (fun _a => _a ≤ ∫ (x : ℝ) in I, q2 * s + width * ∑ i, ∑ b, c i b x) q41
   have q43 := @setIntegral_const ℝ _ Real.measureSpace.toMeasurableSpace _ _ I volume Real.instCompleteSpace (q2 * s)
   have q44 := @congrArg _ Prop _ _ (fun _a => Nat.cast n * q12 ≤ _a + ∫ (a : ℝ) in I, width * ∑ i, ∑ b, c i b a) q43
   have q45 := @congrArg _ Prop _ _ (fun _a => Nat.cast n * q12 ≤ _a + ∫ (a : ℝ) in I, width * ∑ i, ∑ b, c i b a) (@smul_eq_mul ℝ Real.instMul q13 (q2 * s))
   have q47 := @integral_const_mul ℝ Real.measureSpace.toMeasurableSpace (Measure.restrict volume I) ℝ Real.instRCLike width (fun a => ∑ i, ∑ b, c i b a)
   have q48 := @congrArg _ Prop _ _ (fun _a => Nat.cast n * q12 ≤ q14 + _a) q47
   have q49 := @congrArg _ Prop _ _ (fun _a => _a * q12 ≤ q14 + width * ∑ i, ∫ (a : ℝ) in I, ∑ b, c i b a) (DimensionsV.blocks hd)
   have q50 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
   have q51 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
   let q54 : ℝ := Nat.cast u.Y
   let q55 := s / q54 ^ 15
   have q56 := @Finset.sum_const Bool ℝ Finset.univ Real.instAddCommMonoid q55
   have q57 := @nsmul_eq_mul ℝ Real.semiring.toNonAssocSemiring 2 q55
   have q58 := fun (q52 : Step n k) (q53 : q52 ∈ Finset.univ) => Eq.trans q56 q57
   have q59 := Eq.trans (Finset.sum_congr rfl q58) (@Finset.sum_const _ ℝ _ _ _)
   have q60 := @Fintype.card_prod (Fin n) (Fin k) (Fin.fintype n) (Fin.fintype k)
   have q61 := @congrArg _ (ℕ → ℕ) _ _ HMul.hMul (Fintype.card_fin n)
   have q62 := @congrArg _ (ℝ → ℝ) (Finset.card (α := Step n k) Finset.univ) _ HSMul.hSMul (Eq.trans q60 (congr q61 (Fintype.card_fin k)))
   let q63 := Nat.cast 2 * q55
   have q64 := @nsmul_eq_mul ℝ Real.semiring.toNonAssocSemiring (n * k) q63
   have q65 := @congrArg _ (ℝ → ℝ) _ _ HMul.hMul (@Eq.trans ℝ _ _ _ (@Nat.cast_mul ℝ _ n k) (@congr ℝ ℝ _ _ _ _ (@congrArg ℝ _ _ _ _ (DimensionsV.blocks hd)) (@DimensionsV.digits u n k hd)))
   have q66 := Eq.trans (Eq.trans (congrFun' q62 q63) q64) (congrFun' q65 q63)
   have q67 := @congrArg _ Prop _ _ (LE.le (∑ i, ∫ (t : ℝ) in I, ∑ b, c i b t)) (Eq.trans q59 q66)
   have q78 := fun (q68 : Step n k) (q69 : q68 ∈ Finset.univ) => have q72 := (fun (q70 : Bool) (q71 : q70 ∈ Finset.univ) => And.left (hc q68 q70) :); have q73 := (@congrArg _ Prop _ _ (fun (_a : ℝ) => _a ≤ ∑ x : Bool, q55)
     (integral_finsetSum _ q72) :); have q76 := (fun (q74 : Bool) (q75 : q74 ∈ Finset.univ) => And.right (hc q68 q74) :); (Eq.mpr (id q73) (@Finset.sum_le_sum _ _ _ _ _ _ _ q50 q76) :)
   have q79 := Eq.mp q67 (@Finset.sum_le_sum _ _ _ _ _ _ _ q50 q78)
   have q80 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q51 q79 (LT.lt.le width_pos)
   have q81 := @add_le_add _ _ _ q50 (@covariant_swap_add_of_covariant_add _ _ _ q50) _ _ _ _ (@le_rfl ℝ Real.instPreorder q14) q80
   let q84 : ℝ := Nat.cast (ParamV.steps u)
   let q85 := q54 ^ 40 * q84 * q63
   let q86 := q14 + (OfScientific.ofScientific 1 false 90 + OfScientific.ofScientific 1 false 90) * q85
   let q87 := q54 ^ 40 * q12
   let q89 := q54 ^ 31
   let q90 := q89 * q13
   let q91 := s * q90
   have q96 := fun (q88 : 0 < q91) (q92 : 0 ≤ s) => have q95 := (fun (q93 : q90 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q92 q93) q88 :); (HeckeWeil.Money.refuteLe _ _ q95 :)
   let q97 := q54 ^ 7
   have q98 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q99 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q100 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q99
   have q101 := HeckeWeil.Money.NormLemma.tr _ _ _ q100 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q102 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q101
   have q103 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q102) (HeckeWeil.Money.NormLemma.rr q54)
   have q104 := HeckeWeil.Money.Translate.yes _ _ q103 (ParamV.y_big u)
   have q105 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q104
   have q106 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame q54 3) q105
   have q107 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q97) q106
   have q108 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q54) (HeckeWeil.Money.NormLemma.qp_nat 6)
   have q109 := HeckeWeil.Money.NormLemma.tr _ _ _ q108 (HeckeWeil.Money.NormLemma.rpnat q54 6)
   have q110 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q54 7) q109
   have q111 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q110)
   let q112 := q97⁻¹
   have q113 := HeckeWeil.Money.NormLemma.tr _ _ _ q111 (HeckeWeil.Money.NormLemma.ticomm s q112)
   have q114 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv s (q54 ^ 7 :)) q113
   have q115 := HeckeWeil.Money.Translate.r_le _ _ _ _ q114 (HeckeWeil.Money.NormLemma.rr q12)
   have q116 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.mulPP _ _ q107 hs) (HeckeWeil.Money.Translate.yes _ _ q115 hz)
   have q117 := HeckeWeil.Money.DB.mulPP _ _ q116 (HeckeWeil.Money.DB.evenPos _ 40 q105)
   let q119 := q54 ^ 15
   let q120 := q119⁻¹
   let q121 := q54 ^ 40
   let q122 := q84 * (q121 * s)
   let q123 := q120 * q122
   let q124 := HeckeWeil.Money.NormLemma.qp 3999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 * q123
   let q125 := q91 + q124
   let q127 := q12 * q121
   let q129 := HeckeWeil.Money.scale 2 q124
   let q131 := HeckeWeil.Money.scale 2 q91
   have q132 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q125 + HeckeWeil.Money.scale 2 q127) _ (@HeckeWeil.Money.payLeft 2 q131 _ q129 q91 (@HeckeWeil.Money.payLeaf 2 2 q91))
   let q133 := HeckeWeil.Money.scale 4 q91
   have q134 := HeckeWeil.Money.payRight _ _ _ q133 _ (HeckeWeil.Money.payLeaf 2 2 q124)
   have q135 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q125 + HeckeWeil.Money.scale 2 q127) _ q134
   have q137 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q125) _ (HeckeWeil.Money.payLeaf 0 2 q127)
   have q138 := HeckeWeil.Money.payRight _ _ _ (q133 + HeckeWeil.Money.scale 4 q124) _ q137
   have q139 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q127) _ (HeckeWeil.Money.payLeaf 0 2 q125)
   have q140 := HeckeWeil.Money.payRight _ _ _ (q133 + HeckeWeil.Money.scale 4 q124) _ q139
   let q142 := q133 + q129
   let q143 := HeckeWeil.Money.scale 2 q125
   let q144 := q143 + HeckeWeil.Money.scale 0 q127
   have q145 := HeckeWeil.Money.payScale 1 2 (q142 + q144) (q133 + HeckeWeil.Money.scale 4 q124 + q144) q124 (@HeckeWeil.Money.payLeft 2 _ _ _ q124 q134)
   have q146 := HeckeWeil.Money.payRight _ _ _ q142 _ (@HeckeWeil.Money.payRight 1 _ _ q143 q127 (@HeckeWeil.Money.payLeaf 0 1 q127))
   let q147 := q143 + HeckeWeil.Money.scale 1 q127
   have q148 := HeckeWeil.Money.payScale 1 2 (q131 + q129 + q147) (q142 + q147) q91 (@HeckeWeil.Money.payLeft 2 _ q142 _ q91 (@HeckeWeil.Money.payLeft 2 q131 q133 q129 q91 (@HeckeWeil.Money.payLeaf 2 2 q91)))
   have q153 := fun (q118 : q125 = q125) (q126 : q127 ≤ q125) (q128 : q129 < q127) => have q136 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q125 (@HeckeWeil.Money.payLeft 2 _ _ _ q125
     (@HeckeWeil.Money.payLeaf 0 2 q125))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q132 q135) (HeckeWeil.Money.weakenEq _ _ q118) :); have q141 := (HeckeWeil.Money.stepLL _ _ _ q136 (HeckeWeil.Money.payLe _ _ _ _ _ _ q138 q140 q126) :);
     have q152 := (fun (q130 : q131 < q127) => have q149 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q148 (@HeckeWeil.Money.payRight 1 q147 _ _ q127 (@HeckeWeil.Money.payRight 1 _ _ q143 q127 (@HeckeWeil.Money.payLeaf 1 1 q127))) q130 :);
     have q150 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q145 q146 q128) q149 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q141 q150) :) :); (HeckeWeil.Money.refuteLt _ _ q152 :)
   have q154 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q54) (HeckeWeil.Money.NormLemma.qp_nat 30)
   have q155 := HeckeWeil.Money.NormLemma.tr _ _ _ q154 (HeckeWeil.Money.NormLemma.rpnat q54 30)
   have q156 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q54 31) q155
   have q157 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q156 (HeckeWeil.Money.NormLemma.rr s)
   have q158 := HeckeWeil.Money.NormLemma.tr _ _ _ q157 (HeckeWeil.Money.NormLemma.ticomm q89 s)
   have q159 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q13) q158
   have q160 := HeckeWeil.Money.NormLemma.tr _ _ _ q159 (@HeckeWeil.Money.NormLemma.tr _ _ q91 (@HeckeWeil.Money.NormLemma.ticomm q13 _) (@HeckeWeil.Money.NormLemma.tiass s q89 q13))
   have q161 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 90) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 89)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 89)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 90 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q162 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q161
   have q163 := HeckeWeil.Money.NormLemma.tr _ _ _ q162 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q164 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 90) q163
   have q165 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q164 q164
   have q166 := HeckeWeil.Money.NormLemma.qp_add 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl
   have q167 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q54) (HeckeWeil.Money.NormLemma.qp_nat 39)
   have q168 := HeckeWeil.Money.NormLemma.tr _ _ _ q167 (HeckeWeil.Money.NormLemma.rpnat q54 39)
   have q169 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q54 40) q168
   have q170 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q169 (HeckeWeil.Money.NormLemma.rr q84)
   have q171 := HeckeWeil.Money.NormLemma.tr _ _ _ q170 (HeckeWeil.Money.NormLemma.ticomm q121 q84)
   have q172 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q54) (HeckeWeil.Money.NormLemma.qp_nat 14)
   have q173 := HeckeWeil.Money.NormLemma.tr _ _ _ q172 (HeckeWeil.Money.NormLemma.rpnat q54 14)
   have q174 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q54 15) q173
   have q175 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q174)
   have q176 := HeckeWeil.Money.NormLemma.tr _ _ _ q175 (HeckeWeil.Money.NormLemma.ticomm s q120)
   have q177 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv s (q54 ^ 15 :)) q176
   have q178 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q177
   have q179 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q171 q178
   have q180 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 1 0)
   have q181 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass q120 s _) (@HeckeWeil.Money.NormLemma.co₂ _ q120 q120 _ q122 (@HeckeWeil.Money.NormLemma.rr q120) (@HeckeWeil.Money.NormLemma.tr _ _ q122
     (@HeckeWeil.Money.NormLemma.ticomm s _) (@HeckeWeil.Money.NormLemma.tiass q84 q121 s)))
   have q182 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q180 q181
   have q183 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) q182
   have q184 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) q183
   have q185 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q165 q166) (HeckeWeil.Money.NormLemma.tr _ _ _ q179 q184)
   have q186 := HeckeWeil.Money.NormLemma.tr _ _ _ q185 (@HeckeWeil.Money.NormLemma.tr _ _ q124 (@HeckeWeil.Money.NormLemma.tiass' _ _ q123) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q123 q123
     (@HeckeWeil.Money.NormLemma.qp_mul 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 1 0 3999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)
     (@HeckeWeil.Money.NormLemma.rr q123)))
   have q187 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q160 q186
   have q188 := HeckeWeil.Money.Translate.r_lt q86 _ _ _ q187 (@HeckeWeil.Money.NormLemma.tr _ _ q127 (@HeckeWeil.Money.NormLemma.co₂ _ _ q121 q12 q12 q169 (HeckeWeil.Money.NormLemma.rr q12)) (@HeckeWeil.Money.NormLemma.ticomm q121 q12))
   let q191 := Real.log q124
   let q192 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q191
   let q193 := Real.log q127
   have q198 := fun (q190 : q192 < q193) (q194 : 0 < q127) => have q197 := (fun (q195 : q127 ≤ q129) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q127 q193 (@HeckeWeil.Money.Bridge.right q127) _ q129 q192
     (@HeckeWeil.Money.Bridge.dyadic _ q124 q191 (@HeckeWeil.Money.Bridge.right q124) 1) q194 q195) q190 :); (HeckeWeil.Money.refuteLe _ _ q197 :)
   let q200 := Real.log q12
   let q201 := Real.log q121
   let q202 := q200 + q201
   let q204 := Real.log q123
   let q206 := Real.log (q112 * s)
   let q208 := Real.log q112
   let q209 := q208 + Real.log s
   let q211 := Real.log q120
   let q212 := Real.log q122
   let q214 := Real.log q84
   let q215 := Real.log (q121 * s)
   let q218 := Real.log q54
   let q229 := Real.log q97
   let q232 := Real.log q119
   let q235 := HeckeWeil.Money.scale 20480000 (Real.log 1) + HeckeWeil.Money.scale 20480000 q201
   let q236 := HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957134606710000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q235
   let q237 := HeckeWeil.Money.scale 9937715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1 + HeckeWeil.Money.scale 143360000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q236
   let q238 := HeckeWeil.Money.scale 20480000 q232 + HeckeWeil.Money.scale 20480000 q211
   let q239 := HeckeWeil.Money.scale 20480000 (Real.log s) + q238
   let q240 := HeckeWeil.Money.scale 20480000 q193 + HeckeWeil.Money.scale 20480000 q200
   have q241 := HeckeWeil.Money.payLeft _ _ _ q240 _ (HeckeWeil.Money.payLeaf 0 307200000 q218)
   have q242 := HeckeWeil.Money.payRight _ _ _ q237 _ (HeckeWeil.Money.payLeft _ _ _ q239 _ q241)
   let q243 := HeckeWeil.Money.scale 20480000 q215
   let q244 := HeckeWeil.Money.scale 20480000 q212
   let q245 := q244 + HeckeWeil.Money.scale 20480000 q214
   let q246 := q243 + q245
   let q247 := HeckeWeil.Money.scale 20480000 q204
   let q248 := HeckeWeil.Money.scale 20480000 q191
   let q249 := q246 + (q247 + (q248 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q250 := HeckeWeil.Money.scale 20480000 q229
   let q251 := HeckeWeil.Money.scale 20480000 q208
   let q252 := HeckeWeil.Money.scale 20480000 q206
   let q253 := q251 + q252
   let q254 := q250 + q253
   let q255 := q249 + (q254 + (HeckeWeil.Money.scale 143360000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1843200000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0)))))
   let q256 := HeckeWeil.Money.scale 0 q218 + q240
   let q257 := HeckeWeil.Money.scale 307200000 q218 + q240 + q239
   let q258 := q237 + q257 + q255
   have q259 := HeckeWeil.Money.payScale 20480000 15 (q237 + (q256 + q239) + q255) q258 q218 (HeckeWeil.Money.payLeft _ _ _ q255 _ q242)
   have q260 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 q211) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q232)
   have q261 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log s)) _ q260
   have q262 := HeckeWeil.Money.payRight _ _ _ q237 _ (HeckeWeil.Money.payRight _ _ _ q256 _ q261)
   have q264 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 q232) _ (HeckeWeil.Money.payLeaf 0 20480000 q211)
   have q265 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log s)) _ q264
   have q266 := HeckeWeil.Money.payRight _ _ _ q237 _ (HeckeWeil.Money.payRight _ _ _ q256 _ q265)
   have q267 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q211) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q232)
   have q268 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log s)) _ q267
   have q269 := HeckeWeil.Money.payRight _ _ _ q237 _ (HeckeWeil.Money.payRight _ _ _ q256 _ q268)
   have q270 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q255 _ q269)
   have q272 := HeckeWeil.Money.payLeft _ _ _ q253 _ (HeckeWeil.Money.payLeaf 0 20480000 q229)
   have q273 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 143360000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1843200000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0)))) _ q272
   let q274 := HeckeWeil.Money.scale 20480000 q232 + HeckeWeil.Money.scale 0 q211
   let q275 := HeckeWeil.Money.scale 20480000 (Real.log s) + q274
   let q276 := q237 + (q256 + q275)
   have q277 := HeckeWeil.Money.payRight _ _ _ q276 _ (HeckeWeil.Money.payRight _ _ _ q249 _ q273)
   have q278 := HeckeWeil.Money.payRight _ _ _ q237 _ (@HeckeWeil.Money.payLeft 143360000 q256 _ q275 q218 (@HeckeWeil.Money.payLeft 143360000 _ _ q240 q218 (@HeckeWeil.Money.payLeaf 0 143360000 q218)))
   let q279 := q249 + (HeckeWeil.Money.scale 0 q229 + q253 + (HeckeWeil.Money.scale 143360000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1843200000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0)))))
   let q280 := HeckeWeil.Money.scale 143360000 q218 + q240
   let q281 := q280 + q275
   let q282 := q237 + q281
   have q283 := HeckeWeil.Money.payScale 20480000 7 (q276 + q279) (q282 + q279) q218 (HeckeWeil.Money.payLeft _ _ _ q279 _ q278)
   have q285 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 143360000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1843200000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0)))) _ (@HeckeWeil.Money.payRight 20480000 q253 _ q250 q208
     (@HeckeWeil.Money.payLeft 20480000 q251 _ q252 q208 (@HeckeWeil.Money.payLeaf 20480000 20480000 q208)))
   have q286 := HeckeWeil.Money.payRight _ _ _ q282 _ (HeckeWeil.Money.payRight _ _ _ q249 _ q285)
   have q288 := HeckeWeil.Money.payLeaf 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1433600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q289 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 143360000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q288
   have q290 := HeckeWeil.Money.payLeft _ _ _ q281 _ (HeckeWeil.Money.payLeft _ _ _ q236 _ q289)
   let q291 := HeckeWeil.Money.scale 40960000 q208
   let q292 := q250 + (q291 + q252)
   let q293 := q249 + (q292 + (HeckeWeil.Money.scale 143360000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1843200000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0)))))
   let q294 := HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1 + HeckeWeil.Money.scale 143360000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q236 + q281
   let q295 := q294 + q293
   have q296 := HeckeWeil.Money.payScale 143360000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q295 (q282 + q293) 1 (HeckeWeil.Money.payLeft _ _ _ q293 _ q290)
   have q297 := HeckeWeil.Money.payLeaf 143360000 143360000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q298 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1) _ q297
   have q299 := HeckeWeil.Money.payLeft _ _ _ q281 _ (HeckeWeil.Money.payLeft _ _ _ q236 _ q298)
   have q300 := HeckeWeil.Money.payScale 143360000 1 q295 (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1 + HeckeWeil.Money.scale 286720000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q236 + q281 + q293)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q293 _ q299)
   have q304 := HeckeWeil.Money.payLeaf 143360000 143360000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q305 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1843200000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0))) _ q304
   have q306 := HeckeWeil.Money.payRight _ _ _ q249 _ (HeckeWeil.Money.payRight _ _ _ q292 _ q305)
   have q308 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 q201) _ (HeckeWeil.Money.payLeaf 0 20480000 (Real.log 1))
   have q309 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957134606710000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q308
   have q310 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1 + HeckeWeil.Money.scale 143360000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q309
   let q311 := q292 + (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 1843200000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0))))
   have q312 := HeckeWeil.Money.payLeft _ _ _ (q249 + q311) _ (HeckeWeil.Money.payLeft _ _ _ q281 _ q310)
   have q314 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q315 := HeckeWeil.Money.payRight _ _ _ q247 _ (HeckeWeil.Money.payRight _ _ _ q248 _ q314)
   have q316 := HeckeWeil.Money.payLeft _ _ _ q311 _ (HeckeWeil.Money.payRight _ _ _ q246 _ q315)
   let q317 := HeckeWeil.Money.scale 0 (Real.log 1) + HeckeWeil.Money.scale 20480000 q201
   let q318 := HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1 + HeckeWeil.Money.scale 143360000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957134606710000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q317) + q281
   have q319 := HeckeWeil.Money.payLeaf 1843200000 1843200000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q320 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0))) _ q319
   have q321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q320
   let q322 := q248 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   let q323 := q247 + q322
   let q324 := q246 + q323
   have q325 := HeckeWeil.Money.payRight _ _ _ q324 _ (HeckeWeil.Money.payRight _ _ _ q292 _ q321)
   let q326 := q292 + (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 3686400000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0))))
   let q327 := q324 + q326
   let q328 := q318 + q327
   have q329 := HeckeWeil.Money.payScale 20480000 90 (q318 + (q324 + q311)) q328 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q318 _ q325)
   have q330 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0))
   have q331 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3686400000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q330
   have q332 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q331
   have q333 := HeckeWeil.Money.payRight _ _ _ q324 _ (HeckeWeil.Money.payRight _ _ _ q292 _ q332)
   have q334 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q329 (HeckeWeil.Money.payRight _ _ _ q318 _ q333)
   have q337 := HeckeWeil.Money.payLeaf 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957134606710000 1884160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q338 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1 + HeckeWeil.Money.scale 143360000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q317 _ q337)
   have q339 := HeckeWeil.Money.payLeft _ _ _ q327 _ (HeckeWeil.Money.payLeft _ _ _ q281 _ q338)
   have q340 := HeckeWeil.Money.payScale 20480000 92 q328 (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1 + HeckeWeil.Money.scale 143360000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957136490870000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q317) + q281 + q327) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q339
   have q341 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957136490870000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q308
   have q342 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1 + HeckeWeil.Money.scale 143360000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q341
   have q343 := HeckeWeil.Money.payLeft _ _ _ q327 _ (HeckeWeil.Money.payLeft _ _ _ q281 _ q342)
   have q345 := HeckeWeil.Money.payLeft _ _ _ q326 _ (@HeckeWeil.Money.payLeft 20480000 _ q246 q323 q215 (@HeckeWeil.Money.payLeft 20480000 _ q243 q245 q215 (@HeckeWeil.Money.payLeaf 0 20480000 q215)))
   let q346 := HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957136490870000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q235
   let q347 := HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1 + HeckeWeil.Money.scale 143360000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q346
   have q348 := HeckeWeil.Money.payRight _ _ _ (q347 + q281) _ q345
   have q349 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q201)
   have q350 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957136490870000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q349
   have q351 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1 + HeckeWeil.Money.scale 143360000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q350
   let q352 := HeckeWeil.Money.scale 0 q215 + q245 + q323 + q326
   have q353 := HeckeWeil.Money.payLeft _ _ _ q352 _ (HeckeWeil.Money.payLeft _ _ _ q281 _ q351)
   let q354 := HeckeWeil.Money.scale 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1 + HeckeWeil.Money.scale 143360000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957136490870000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 20480000 (Real.log 1) + HeckeWeil.Money.scale 40960000 q201))
   have q355 := HeckeWeil.Money.payRight _ _ _ q354 _ (@HeckeWeil.Money.payRight 20480000 q275 _ q280 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q274 _ (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
   have q356 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q353 (HeckeWeil.Money.payLeft _ _ _ q352 _ q355)
   have q358 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 q214) _ (HeckeWeil.Money.payLeaf 0 20480000 q212)
   have q359 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q215) _ q358
   have q360 := HeckeWeil.Money.payLeft _ _ _ q326 _ (HeckeWeil.Money.payLeft _ _ _ q323 _ q359)
   let q361 := HeckeWeil.Money.scale 40960000 (Real.log s)
   let q362 := q354 + (q280 + (q361 + q274))
   have q363 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q212) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q214)
   have q364 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q215) _ q363
   have q365 := HeckeWeil.Money.payLeft _ _ _ q326 _ (HeckeWeil.Money.payLeft _ _ _ q323 _ q364)
   have q366 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q212 + HeckeWeil.Money.scale 40960000 q214) _ (HeckeWeil.Money.payLeaf 0 20480000 q215)
   have q367 := HeckeWeil.Money.payLeft _ _ _ q326 _ (HeckeWeil.Money.payLeft _ _ _ q323 _ q366)
   have q368 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q362 _ q365) (HeckeWeil.Money.payRight _ _ _ q362 _ q367)
   have q372 := HeckeWeil.Money.payRight _ _ _ (q243 + (HeckeWeil.Money.scale 0 q212 + HeckeWeil.Money.scale 40960000 q214)) _ (@HeckeWeil.Money.payLeft 20480000 _ q247 q322 q204 (@HeckeWeil.Money.payLeaf 0 20480000 q204))
   have q373 := HeckeWeil.Money.payRight _ _ _ q362 _ (HeckeWeil.Money.payLeft _ _ _ q326 _ q372)
   have q374 := HeckeWeil.Money.payRight _ _ _ q354 _ (@HeckeWeil.Money.payRight 20480000 _ _ q280 q211 (@HeckeWeil.Money.payRight 20480000 q274 q238 q361 q211 (@HeckeWeil.Money.payRight 20480000 _ _ _ q211
     (HeckeWeil.Money.payLeaf 0 20480000 q211))))
   let q375 := HeckeWeil.Money.scale 0 q204 + q322
   have q376 := HeckeWeil.Money.payLeft _ _ _ (q243 + (HeckeWeil.Money.scale 0 q212 + HeckeWeil.Money.scale 40960000 q214) + q375 + q326) _ q374
   have q377 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 q214) _ (HeckeWeil.Money.payLeaf 0 20480000 q212)
   have q378 := HeckeWeil.Money.payLeft _ _ _ q375 _ (HeckeWeil.Money.payRight _ _ _ q243 _ q377)
   have q379 := HeckeWeil.Money.payRight _ _ _ (q354 + (q280 + (q361 + q238))) _ (HeckeWeil.Money.payLeft _ _ _ q326 _ q378)
   have q381 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 3686400000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0)))) _ (@HeckeWeil.Money.payRight 20480000 q253 _ q250 q208
     (@HeckeWeil.Money.payLeft 20480000 q251 q291 q252 q208 (@HeckeWeil.Money.payLeaf 20480000 20480000 q208)))
   let q382 := q243 + (q244 + HeckeWeil.Money.scale 40960000 q214)
   let q383 := q382 + q375
   let q384 := q354 + (q280 + q239)
   have q385 := HeckeWeil.Money.payRight _ _ _ q384 _ (HeckeWeil.Money.payRight _ _ _ q383 _ q381)
   have q386 := HeckeWeil.Money.payRight _ _ _ q354 _ (@HeckeWeil.Money.payRight 20480000 q239 _ q280 _ (@HeckeWeil.Money.payLeft 20480000 _ q361 q238 _ (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
   have q387 := HeckeWeil.Money.payLeft _ _ _ (q383 + q326) _ q386
   have q388 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 3686400000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0)))) _ (@HeckeWeil.Money.payRight 20480000 q253 _ q250 q206
     (@HeckeWeil.Money.payRight 20480000 q252 _ q251 q206 (@HeckeWeil.Money.payLeaf 20480000 20480000 q206)))
   have q389 := HeckeWeil.Money.payRight _ _ _ q384 _ (HeckeWeil.Money.payRight _ _ _ q383 _ q388)
   have q391 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _
     (HeckeWeil.Money.payLeaf 0 20480000 q191)
   have q392 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q204) _ q391
   let q393 := HeckeWeil.Money.scale 40960000 q206
   let q394 := q250 + (q251 + q393)
   let q395 := q394 + (HeckeWeil.Money.scale 286720000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 3686400000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0))))
   have q396 := HeckeWeil.Money.payLeft _ _ _ q395 _ (HeckeWeil.Money.payRight _ _ _ q382 _ q392)
   have q397 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q191) _ q314
   have q398 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q204) _ q397
   have q399 := HeckeWeil.Money.payLeft _ _ _ q395 _ (HeckeWeil.Money.payRight _ _ _ q382 _ q398)
   have q400 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q191 + HeckeWeil.Money.scale 20480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 20480000 q204)
   have q401 := HeckeWeil.Money.payLeft _ _ _ q395 _ (HeckeWeil.Money.payRight _ _ _ q382 _ q400)
   have q402 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q384 _ q399) (HeckeWeil.Money.payRight _ _ _ q384 _ q401)
   have q404 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 q193) _ (HeckeWeil.Money.payLeaf 0 20480000 q200)
   have q405 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 143360000 q218) _ q404
   have q406 := HeckeWeil.Money.payRight _ _ _ q347 _ (HeckeWeil.Money.payLeft _ _ _ q239 _ q405)
   let q407 := q247 + (HeckeWeil.Money.scale 0 q191 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 3999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q408 := q382 + q407
   let q409 := q408 + q395
   have q410 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q409 _ q406) (@HeckeWeil.Money.payLeft 20480000 _ q384 q409 q201 (@HeckeWeil.Money.payLeft 20480000 q347 q354 _ q201 q351))
   let q411 := HeckeWeil.Money.scale 0 q200
   have q412 := HeckeWeil.Money.payLeft _ _ _ q411 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q193)
   have q413 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 143360000 q218) _ q412
   have q414 := HeckeWeil.Money.payRight _ _ _ q347 _ (HeckeWeil.Money.payLeft _ _ _ q239 _ q413)
   let q416 := HeckeWeil.Money.scale 40960000 q193
   let q417 := q416 + q411
   let q418 := HeckeWeil.Money.scale 143360000 q218 + q417 + q239
   have q419 := HeckeWeil.Money.payLeaf 0 9936281599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1
   have q420 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 143360000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q419
   have q421 := HeckeWeil.Money.payLeft _ _ _ q418 _ (HeckeWeil.Money.payLeft _ _ _ q346 _ q420)
   let q422 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 143360000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q346 + q418 + q409
   have q423 := HeckeWeil.Money.payScale 1433599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995712842212 6931 q422 (q347 + q418 + q409) 1 (HeckeWeil.Money.payLeft _ _ _ q409 _ q421)
   have q424 := HeckeWeil.Money.payLeaf 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957136490870000 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957128422120000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q425 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 143360000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q235 _ q424)
   have q426 := HeckeWeil.Money.payLeft _ _ _ q409 _ (HeckeWeil.Money.payLeft _ _ _ q418 _ q425)
   let q427 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 143360000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 28671999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914264912990000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q235) + q418 + q409
   have q428 := HeckeWeil.Money.payScale 1433599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995712842212 10000 q422 q427 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q426
   have q431 := HeckeWeil.Money.payLeaf 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957130306280000 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957134606710000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q432 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 143360000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q235 _ q431)
   have q433 := HeckeWeil.Money.payLeft _ _ _ q409 _ (HeckeWeil.Money.payLeft _ _ _ q418 _ q432)
   let q434 := HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957130306280000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q235
   let q435 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 143360000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q434 + q418 + q409
   have q436 := HeckeWeil.Money.payScale 1433599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995713460671 10000 q435 q427 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q433
   have q437 := HeckeWeil.Money.payLeaf 0 9937715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1
   have q438 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 143360000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q437
   have q439 := HeckeWeil.Money.payLeft _ _ _ q418 _ (HeckeWeil.Money.payLeft _ _ _ q434 _ q438)
   let q440 := HeckeWeil.Money.scale 9937715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1 + HeckeWeil.Money.scale 143360000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q434
   let q441 := q440 + q418
   have q442 := HeckeWeil.Money.payScale 1433599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995713460671 6932 q435 (q441 + q409) 1 (HeckeWeil.Money.payLeft _ _ _ q409 _ q439)
   have q443 := HeckeWeil.Money.payRight _ _ _ q441 _ (@HeckeWeil.Money.payRight 143360000 _ q395 q408 _ (@HeckeWeil.Money.payRight 143360000 _ _ q394 _ (@HeckeWeil.Money.payLeft 143360000 _ _ _ _ q304)))
   have q444 := HeckeWeil.Money.payRight _ _ _ q440 _ (@HeckeWeil.Money.payLeft 143360000 _ _ q239 q218 (@HeckeWeil.Money.payLeft 143360000 _ _ q417 q218 (@HeckeWeil.Money.payLeaf 143360000 143360000 q218)))
   let q445 := q394 + (HeckeWeil.Money.scale 143360000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 3686400000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0))))
   have q446 := HeckeWeil.Money.payLeft _ _ _ (q408 + q445) _ q444
   have q447 := HeckeWeil.Money.payLeft _ _ _ q407 _ (@HeckeWeil.Money.payRight 20480000 q245 _ q243 q214 (@HeckeWeil.Money.payRight 20480000 _ _ q244 q214 (HeckeWeil.Money.payLeaf 20480000 20480000 q214)))
   have q448 := HeckeWeil.Money.payRight _ _ _ (q440 + (HeckeWeil.Money.scale 286720000 q218 + q417 + q239)) _ (HeckeWeil.Money.payLeft _ _ _ q445 _ q447)
   have q449 := HeckeWeil.Money.payRight _ _ _ q440 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q239 q218 (@HeckeWeil.Money.payLeft 20480000 _ _ q417 q218 (@HeckeWeil.Money.payLeaf 286720000 20480000 q218)))
   let q450 := q246 + q407
   have q451 := HeckeWeil.Money.payLeft _ _ _ (q450 + q445) _ q449
   have q454 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 143360000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 3686400000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0)))) _ (@HeckeWeil.Money.payRight 20480000 q253 _ q250 q206
     (@HeckeWeil.Money.payRight 20480000 q252 q393 q251 q206 (@HeckeWeil.Money.payLeaf 20480000 20480000 q206)))
   have q455 := HeckeWeil.Money.payRight _ _ _ (q440 + (HeckeWeil.Money.scale 307200000 q218 + q417 + q239)) _ (HeckeWeil.Money.payRight _ _ _ q450 _ q454)
   have q456 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 307200000 q218) _ (@HeckeWeil.Money.payRight 20480000 q411 _ q416 q200 (HeckeWeil.Money.payLeaf 0 20480000 q200))
   have q457 := HeckeWeil.Money.payRight _ _ _ q440 _ (HeckeWeil.Money.payLeft _ _ _ q239 _ q456)
   let q458 := q254 + (HeckeWeil.Money.scale 143360000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 3686400000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0))))
   let q459 := q450 + q458
   have q461 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 q200) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q193)
   have q462 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 307200000 q218) _ q461
   have q463 := HeckeWeil.Money.payRight _ _ _ q440 _ (HeckeWeil.Money.payLeft _ _ _ q239 _ q462)
   have q464 := HeckeWeil.Money.payLeaf 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957130306280000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q465 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9937715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1 + HeckeWeil.Money.scale 143360000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q235 _ q464)
   have q466 := HeckeWeil.Money.payLeft _ _ _ q459 _ (HeckeWeil.Money.payLeft _ _ _ q257 _ q465)
   let q467 := HeckeWeil.Money.scale 9937715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1 + HeckeWeil.Money.scale 143360000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957130326760000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q235) + q257
   have q468 := HeckeWeil.Money.payScale 20480000 1 (q440 + q257 + q459) (q467 + q459) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q466
   have q469 := HeckeWeil.Money.payLeft _ _ _ q458 _ (@HeckeWeil.Money.payRight 20480000 q407 _ q246 q191 (@HeckeWeil.Money.payRight 20480000 _ _ q247 q191 (@HeckeWeil.Money.payLeft 20480000 _ q248 _ q191
     (HeckeWeil.Money.payLeaf 0 20480000 q191))))
   have q470 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q468 (HeckeWeil.Money.payRight _ _ _ q467 _ q469)
   have q472 := HeckeWeil.Money.payRight _ _ _ q467 _ (@HeckeWeil.Money.payRight 1843200000 _ q458 q249 _ (@HeckeWeil.Money.payRight 1843200000 _ _ q254 _ (@HeckeWeil.Money.payRight 1843200000 _ _ _ _ q320)))
   let q473 := q467 + q255
   have q474 := HeckeWeil.Money.payScale 450000 4096 q473 (q467 + (q249 + q458)) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q472
   have q475 := HeckeWeil.Money.payLeaf 14335999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999957130326760000 4279950000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q476 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9937715199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999970285709371372 1 + HeckeWeil.Money.scale 143360000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q235 _ q475)
   have q477 := HeckeWeil.Money.payLeft _ _ _ q255 _ (HeckeWeil.Money.payLeft _ _ _ q257 _ q476)
   have q478 := HeckeWeil.Money.payScale 450000 9511 q473 q258 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q477
   have q483 := fun (q199 : q193 = q202) (q203 : q191 = Real.log (HeckeWeil.Money.NormLemma.qp 3999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q204) (q205 : q206 ≤ q200) (q207 : q206 = q209)
     (q210 : q204 = q211 + q212) (q213 : q212 = q214 + q215) (q216 : q215 = q201 + Real.log s) (q217 : q214 ≤ q218) (q219 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q218) (q220 : HeckeWeil.Money.scale 4096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q221 : Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0) = HeckeWeil.Money.scale 92 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q222 : Real.log (HeckeWeil.Money.NormLemma.qp 3999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 90 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 4951760157141521099596496895 0)) (q223 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
     (q224 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q225 : Real.log 1 = 0) (q226 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q227 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q228 : q208 = -q229) (q230 : q229 = HeckeWeil.Money.scale 7 q218) (q231 : q211 = -q232) (q233 : q232 = HeckeWeil.Money.scale 15 q218) => have q263 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q259 (HeckeWeil.Money.payLeft _ _ _ q255 _ q262)
     (HeckeWeil.Money.flipEq _ _ q233) :); have q271 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q255 _ q266) q270 (HeckeWeil.Money.weakenEq _ _ q231) :); have q284 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q277 q283
     (HeckeWeil.Money.weakenEq _ _ q230) :); have q287 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 20480000 _ _ q229 (@HeckeWeil.Money.payRight 20480000 q279 q255 q282 q229
     (HeckeWeil.Money.payRight _ _ _ q249 _ q273))) q286 (HeckeWeil.Money.flipEq _ _ q228) :); have q301 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q296 q300 (@HeckeWeil.Money.flipEq _ _ q227) :); have q302 := (HeckeWeil.Money.stepLL _ _ _ q284
     (HeckeWeil.Money.stepLL _ _ _ q287 q301) :); have q303 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q263 q271) q302 :); have q307 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q293 _ q299)
     (HeckeWeil.Money.payRight _ _ _ q294 _ q306) (@HeckeWeil.Money.flipEq _ _ q226) :); have q313 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q312 (@HeckeWeil.Money.payZero 20480000 _) (HeckeWeil.Money.weakenEq _ _ q225) :);
     have q335 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q318 _ q316) q334 (@HeckeWeil.Money.weakenEq _ _ q222) :); have q336 := (HeckeWeil.Money.stepLL _ _ _ q307 (HeckeWeil.Money.stepLL _ _ _ q313 q335) :);
     have q344 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q318 _ q333) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q340 q343) (@HeckeWeil.Money.weakenEq _ _ q221) :);
     have q357 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q348 q356 (@HeckeWeil.Money.weakenEq q215 _ q216) :); have q369 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q362 _ q360) q368
     (@HeckeWeil.Money.weakenEq q212 _ q213) :); have q370 := (HeckeWeil.Money.stepLL _ _ _ q344 (HeckeWeil.Money.stepLL _ _ _ q357 q369) :); have q371 := (HeckeWeil.Money.stepLL _ _ _ q303 (HeckeWeil.Money.stepLL _ _ _ q336 q370) :);
     have q380 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q373 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q376 q379) (@HeckeWeil.Money.weakenEq q204 _ q210) :); have q390 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q385 q387) q389 (HeckeWeil.Money.flipEq _ _ q207) :); have q403 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q384 _ q396) q402 (@HeckeWeil.Money.weakenEq q191 _ q203) :);
     have q415 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q410 (HeckeWeil.Money.payLeft _ _ _ q409 _ q414) (HeckeWeil.Money.flipEq _ _ q199) :); have q429 := (HeckeWeil.Money.stepLT _ _ _ q415
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q423 q428 q224) :); have q430 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q380 q390) (HeckeWeil.Money.stepLT _ _ _ q403 q429) :); have q452 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q443 q446 q219) (HeckeWeil.Money.payLe _ _ _ _ _ _ q448 q451 q217) :); have q453 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q436 q442 q223) q452 :);
     have q460 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q455 (HeckeWeil.Money.payLeft _ _ _ q459 _ q457) q205 :); have q482 := (fun (q234 : q193 ≤ q192) => have q471 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q459 _ q463) q470 q234 :); have q479 := (HeckeWeil.Money.stepLL _ _ _ q471 (HeckeWeil.Money.payLe _ _ _ _ _ _ q474 q478 q220) :); have q480 := (HeckeWeil.Money.stepTL _ _ _ q453
     (HeckeWeil.Money.stepLL _ _ _ q460 q479) :); have q481 := (HeckeWeil.Money.stepLT _ _ _ q371 (HeckeWeil.Money.stepTT _ _ _ q430 q480) :); (HeckeWeil.Money.crash _ q481 :) :); (HeckeWeil.Money.refuteLe _ _ q482 :)
   have q484 := HeckeWeil.Money.DB.scaleSame 3999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 q123
   have q485 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame q54 7) q105
   have q486 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q119) q485
   have q487 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr q84)
   have q488 := HeckeWeil.Money.Translate.yes _ _ q487 (And.left (ParamV.steps_bounds u))
   have q489 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q488
   have q490 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 40 q105) hs
   have q491 := HeckeWeil.Money.DB.mulPP _ _ q486 (HeckeWeil.Money.DB.mulPP _ _ q489 q490)
   have q492 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.Same.pos q484 q491)
   have q493 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.mulPP _ _ q107 hs) (HeckeWeil.Money.Translate.yes _ _ q115 hz)
   have q494 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q107 hs)
   have q495 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q489 q490)
   have q496 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q84) (HeckeWeil.Money.NormLemma.rr q54)
   have q497 := HeckeWeil.Money.Translate.yes _ _ q496 (And.right (ParamV.steps_bounds u))
   have q498 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
   have q499 := HeckeWeil.Money.LogConst.splitLog 4951760157141521099596496895 1 92 0 rfl
   have q500 := HeckeWeil.Money.LogConst.splitLog 3999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 4 90 4951760157141521099596496895 rfl
   have q501 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q502 := HeckeWeil.Money.protectCut _ q483 (HeckeWeil.Money.DB.mulLogP _ _ q117) q492 q493 q494 (HeckeWeil.Money.DB.mulLogP _ _ q491) q495 (HeckeWeil.Money.DB.mulLogP _ _ q490) (HeckeWeil.Money.DB.logPosLe _ _ q489 q497)
     (@HeckeWeil.Money.DB.logPosLe _ q54 (@Real.exp_pos _) q104) q498 q499 q500 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q501 (Real.log_inv q97) (HeckeWeil.Money.DB.powLog q54 7)
     (Real.log_inv q119) (HeckeWeil.Money.DB.powLog q54 15)
   have q506 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q54)
   have q507 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame q54 15) q506
   let q509 := Real.log q91
   let q530 := Real.log q89
   let q533 := HeckeWeil.Money.scale 163840000 (Real.log 1) + HeckeWeil.Money.scale 40960000 q201
   let q534 := HeckeWeil.Money.scale 5678694399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979910981670000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q533)
   let q535 := HeckeWeil.Money.scale 40960000 q530
   let q536 := Real.log q90
   let q537 := HeckeWeil.Money.scale 40960000 q536
   let q538 := Real.log q13
   let q539 := q537 + HeckeWeil.Money.scale 40960000 q538
   let q540 := q535 + q539
   let q541 := HeckeWeil.Money.scale 40960000 q200
   let q542 := q416 + q541
   have q543 := HeckeWeil.Money.payLeft _ _ _ q542 _ (HeckeWeil.Money.payLeaf 0 1638400000 q218)
   have q544 := HeckeWeil.Money.payRight _ _ _ q534 _ (HeckeWeil.Money.payLeft _ _ _ q540 _ q543)
   let q545 := HeckeWeil.Money.scale 40960000 q509
   let q546 := q545 + q361
   let q547 := HeckeWeil.Money.scale 40960000 q229
   let q548 := q291 + q393
   let q549 := q547 + q548
   let q550 := q546 + q549
   let q551 := q550 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   let q552 := HeckeWeil.Money.scale 0 q218 + q542
   let q553 := q552 + q540
   let q554 := HeckeWeil.Money.scale 1638400000 q218
   let q555 := q554 + q542 + q540
   let q556 := q534 + q555 + q551
   have q557 := HeckeWeil.Money.payScale 40960000 40 (q534 + q553 + q551) q556 q218 (HeckeWeil.Money.payLeft _ _ _ q551 _ q544)
   have q558 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q201)
   have q559 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979910981670000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q558
   have q560 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5678694399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q559
   have q561 := HeckeWeil.Money.payLeft _ _ _ q551 _ (HeckeWeil.Money.payLeft _ _ _ q553 _ q560)
   let q563 := HeckeWeil.Money.scale 163840000 (Real.log 1) + HeckeWeil.Money.scale 81920000 q201
   let q564 := HeckeWeil.Money.scale 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979910981670000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q563
   let q565 := HeckeWeil.Money.scale 5678694399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q564
   have q566 := HeckeWeil.Money.payRight _ _ _ q565 _ (@HeckeWeil.Money.payRight 40960000 _ q540 q552 q530 (@HeckeWeil.Money.payLeft 40960000 _ q535 q539 q530 (@HeckeWeil.Money.payLeaf 0 40960000 q530)))
   have q567 := HeckeWeil.Money.payLeft _ _ _ q542 _ (HeckeWeil.Money.payLeaf 0 1269760000 q218)
   let q568 := HeckeWeil.Money.scale 0 q530 + q539
   have q569 := HeckeWeil.Money.payRight _ _ _ q565 _ (HeckeWeil.Money.payLeft _ _ _ q568 _ q567)
   let q570 := q565 + (HeckeWeil.Money.scale 1269760000 q218 + q542 + q568)
   have q571 := HeckeWeil.Money.payScale 40960000 31 (q565 + (q552 + q568) + q551) (q570 + q551) q218 (HeckeWeil.Money.payLeft _ _ _ q551 _ q569)
   have q573 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _
     (@HeckeWeil.Money.payRight 40960000 _ q549 q546 q229 (@HeckeWeil.Money.payLeft 40960000 _ q547 q548 q229 (@HeckeWeil.Money.payLeaf 0 40960000 q229)))
   have q574 := HeckeWeil.Money.payRight _ _ _ q565 _ (@HeckeWeil.Money.payLeft 286720000 _ _ q568 q218 (@HeckeWeil.Money.payLeft 286720000 _ _ q542 q218 (@HeckeWeil.Money.payLeaf 1269760000 286720000 q218)))
   let q575 := q546 + (HeckeWeil.Money.scale 0 q229 + q548) + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   let q576 := HeckeWeil.Money.scale 1556480000 q218 + q542 + q568
   let q577 := q565 + q576
   have q578 := HeckeWeil.Money.payScale 40960000 7 (q570 + q575) (q577 + q575) q218 (HeckeWeil.Money.payLeft _ _ _ q575 _ q574)
   have q580 := HeckeWeil.Money.payRight _ _ _ q546 _ (@HeckeWeil.Money.payRight 40960000 q548 _ q547 q208 (@HeckeWeil.Money.payLeft 40960000 q291 _ q393 q208 (@HeckeWeil.Money.payLeaf 40960000 40960000 q208)))
   have q581 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ q580
   have q583 := HeckeWeil.Money.payLeaf 5677875199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q584 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q583
   have q585 := HeckeWeil.Money.payLeft _ _ _ q576 _ (HeckeWeil.Money.payLeft _ _ _ q564 _ q584)
   let q586 := q546 + (q547 + (HeckeWeil.Money.scale 81920000 q208 + q393))
   let q587 := q586 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   let q588 := HeckeWeil.Money.scale 5677875199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q564 + q576
   let q589 := q588 + q587
   have q590 := HeckeWeil.Money.payScale 81920000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q589 (q577 + q587) 1 (HeckeWeil.Money.payLeft _ _ _ q587 _ q585)
   have q591 := HeckeWeil.Money.payLeaf 81920000 81920000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q592 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5677875199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1) _ q591
   have q593 := HeckeWeil.Money.payLeft _ _ _ q576 _ (HeckeWeil.Money.payLeft _ _ _ q564 _ q592)
   have q594 := HeckeWeil.Money.payScale 81920000 1 q589 (HeckeWeil.Money.scale 5677875199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1 + HeckeWeil.Money.scale 163840000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q564 + q576 + q587)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q587 _ q593)
   have q598 := HeckeWeil.Money.payLeaf 81920000 81920000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q599 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ q598
   have q600 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q599
   have q601 := HeckeWeil.Money.payRight _ _ _ q588 _ (HeckeWeil.Money.payRight _ _ _ q586 _ q600)
   have q603 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 q201) _ (HeckeWeil.Money.payLeaf 0 163840000 (Real.log 1))
   have q604 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979910981670000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q603
   have q605 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5677875199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q604
   have q606 := HeckeWeil.Money.payLeft _ _ _ (q586 + (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))) _
     (HeckeWeil.Money.payLeft _ _ _ q576 _ q605)
   have q608 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))
   have q609 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ q608
   have q610 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q609
   have q611 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q610
   let q612 := HeckeWeil.Money.scale 0 (Real.log 1) + HeckeWeil.Money.scale 81920000 q201
   let q613 := HeckeWeil.Money.scale 5677875199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979910981670000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q612) + q576
   have q614 := HeckeWeil.Money.payRight _ _ _ q613 _ (HeckeWeil.Money.payRight _ _ _ q586 _ q611)
   have q615 := HeckeWeil.Money.payLeaf 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979910981670000 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q616 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5677875199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q612 _ q615)
   let q617 := q586 + (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   have q618 := HeckeWeil.Money.payLeft _ _ _ q617 _ (HeckeWeil.Money.payLeft _ _ _ q576 _ q616)
   let q619 := HeckeWeil.Money.scale 5677875199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979911841830000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q612) + q576
   let q620 := q619 + q617
   have q621 := HeckeWeil.Money.payScale 40960000 21 (q613 + q617) q620 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q618
   have q622 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))
   have q623 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))) _ q622
   have q624 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q623
   have q625 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q624
   have q626 := HeckeWeil.Money.payRight _ _ _ q619 _ (HeckeWeil.Money.payRight _ _ _ q586 _ q625)
   have q629 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))
   have q630 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q629
   have q631 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ q630
   have q632 := HeckeWeil.Money.payRight _ _ _ q619 _ (HeckeWeil.Money.payRight _ _ _ q586 _ q631)
   have q633 := HeckeWeil.Money.payScale 40960000 1 q620 (q619 + (q586 + (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 81920000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) q632
   have q634 := HeckeWeil.Money.payLeaf 163840000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
   have q635 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q634
   have q636 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q635
   have q637 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ q636
   have q638 := HeckeWeil.Money.payRight _ _ _ q619 _ (HeckeWeil.Money.payRight _ _ _ q586 _ q637)
   have q640 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q629
   have q641 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ q640
   have q642 := HeckeWeil.Money.payRight _ _ _ q619 _ (HeckeWeil.Money.payRight _ _ _ q586 _ q641)
   have q643 := HeckeWeil.Money.payLeaf 204800000 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
   have q644 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q643
   have q645 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q644
   have q646 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ q645
   have q647 := HeckeWeil.Money.payRight _ _ _ q619 _ (HeckeWeil.Money.payRight _ _ _ q586 _ q646)
   have q648 := HeckeWeil.Money.payScale 40960000 3 (q619 + (q586 + (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))))
     (q619 + (q586 + (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 327680000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) q647
   have q649 := HeckeWeil.Money.payLeaf 860160000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q650 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 327680000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ q649
   have q651 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q650
   have q652 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ q651
   have q653 := HeckeWeil.Money.payRight _ _ _ q619 _ (HeckeWeil.Money.payRight _ _ _ q586 _ q652)
   have q655 := HeckeWeil.Money.payLeaf 163840000 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
   have q656 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 901120000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q655
   have q657 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q656
   have q658 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ q657
   have q659 := HeckeWeil.Money.payRight _ _ _ q619 _ (HeckeWeil.Money.payRight _ _ _ q586 _ q658)
   have q660 := HeckeWeil.Money.payLeaf 901120000 819200000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q661 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ q660
   have q662 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q661
   have q663 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ q662
   have q664 := HeckeWeil.Money.payRight _ _ _ q619 _ (HeckeWeil.Money.payRight _ _ _ q586 _ q663)
   let q665 := q586 + (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   have q666 := HeckeWeil.Money.payScale 163840000 5 (q619 + (q586 + (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 901120000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (q619 + q665)
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q664
   have q667 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979911841830000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q603
   have q668 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5677875199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q667
   have q669 := HeckeWeil.Money.payLeft _ _ _ q665 _ (HeckeWeil.Money.payLeft _ _ _ q576 _ q668)
   let q673 := q545 + HeckeWeil.Money.scale 0 (Real.log s)
   have q674 := HeckeWeil.Money.payRight _ _ _ q673 _ (@HeckeWeil.Money.payRight 40960000 q548 _ q547 q208 (@HeckeWeil.Money.payLeft 40960000 q291 _ q393 q208 (@HeckeWeil.Money.payLeaf 40960000 40960000 q208)))
   have q675 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ q674
   let q676 := HeckeWeil.Money.scale 5677875199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979911841830000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q563) + q576
   have q677 := HeckeWeil.Money.payRight _ _ _ q545 _ (HeckeWeil.Money.payLeaf 0 40960000 (Real.log s))
   have q678 := HeckeWeil.Money.payLeft _ _ _ (q547 + (HeckeWeil.Money.scale 81920000 q208 + q393)) _ q677
   have q679 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ q678
   have q680 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q676 _ q675) (HeckeWeil.Money.payRight _ _ _ q676 _ q679)
   have q681 := HeckeWeil.Money.payRight _ _ _ q673 _ (@HeckeWeil.Money.payRight 40960000 q548 _ q547 q206 (@HeckeWeil.Money.payRight 40960000 q393 _ q291 q206 (@HeckeWeil.Money.payLeaf 40960000 40960000 q206)))
   have q682 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ q681
   have q684 := HeckeWeil.Money.payRight _ _ _ q416 _ (HeckeWeil.Money.payLeaf 0 40960000 q200)
   have q685 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1556480000 q218) _ q684
   let q686 := HeckeWeil.Money.scale 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979911841830000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q533
   let q687 := HeckeWeil.Money.scale 5677875199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q686
   have q688 := HeckeWeil.Money.payRight _ _ _ q687 _ (HeckeWeil.Money.payLeft _ _ _ q568 _ q685)
   let q689 := q547 + (q291 + HeckeWeil.Money.scale 81920000 q206)
   let q690 := q673 + q689 + (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   have q691 := HeckeWeil.Money.payLeft _ _ _ q690 _ (@HeckeWeil.Money.payLeft 40960000 q687 _ q576 q201 (@HeckeWeil.Money.payRight 40960000 q686 _ _ q201 (@HeckeWeil.Money.payRight 40960000 q533 q563 _ q201 q558)))
   have q692 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q690 _ q688) q691
   have q693 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1556480000 q218) _ (@HeckeWeil.Money.payLeft 40960000 q416 _ q411 q193 (@HeckeWeil.Money.payLeaf 40960000 40960000 q193))
   have q694 := HeckeWeil.Money.payRight _ _ _ q687 _ (HeckeWeil.Money.payLeft _ _ _ q568 _ q693)
   let q696 := HeckeWeil.Money.scale 81920000 q193
   let q697 := q696 + q411
   let q698 := HeckeWeil.Money.scale 1556480000 q218 + q697
   have q699 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 q538) _ (HeckeWeil.Money.payLeaf 0 40960000 q536)
   have q700 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q530) _ q699
   have q701 := HeckeWeil.Money.payRight _ _ _ q687 _ (HeckeWeil.Money.payRight _ _ _ q698 _ q700)
   have q702 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q536 + HeckeWeil.Money.scale 40960000 q538) _ (HeckeWeil.Money.payLeaf 0 40960000 q530)
   have q703 := HeckeWeil.Money.payRight _ _ _ q687 _ (HeckeWeil.Money.payRight _ _ _ q698 _ q702)
   have q704 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q536) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q538)
   have q705 := HeckeWeil.Money.payRight _ _ _ q698 _ (HeckeWeil.Money.payRight _ _ _ q535 _ q704)
   have q706 := HeckeWeil.Money.payLeft _ _ _ q690 _ (HeckeWeil.Money.payRight _ _ _ q687 _ q705)
   have q707 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q690 _ q703) q706
   have q709 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _
     (@HeckeWeil.Money.payLeft 40960000 _ q673 q689 q509 (@HeckeWeil.Money.payLeft 40960000 _ q545 _ q509 (@HeckeWeil.Money.payLeaf 0 40960000 q509)))
   let q710 := q687 + (q698 + (q535 + (HeckeWeil.Money.scale 0 q536 + HeckeWeil.Money.scale 81920000 q538)))
   have q711 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q509) _ (HeckeWeil.Money.payLeaf 0 40960000 (Real.log s))
   have q712 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _
     (HeckeWeil.Money.payLeft _ _ _ q689 _ q711)
   have q713 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 q538) _ (HeckeWeil.Money.payLeaf 0 40960000 q536)
   have q714 := HeckeWeil.Money.payRight _ _ _ q698 _ (HeckeWeil.Money.payRight _ _ _ q535 _ q713)
   let q715 := HeckeWeil.Money.scale 0 q509 + q361
   let q716 := q715 + q689
   let q717 := q716 + (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   have q718 := HeckeWeil.Money.payLeft _ _ _ q717 _ (HeckeWeil.Money.payRight _ _ _ q687 _ q714)
   have q719 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q710 _ q712) q718
   let q723 := q535 + (q537 + HeckeWeil.Money.scale 81920000 q538)
   let q724 := q698 + q723
   have q725 := HeckeWeil.Money.payLeaf 0 5677875199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1
   have q726 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q725
   have q727 := HeckeWeil.Money.payLeft _ _ _ q724 _ (HeckeWeil.Money.payLeft _ _ _ q686 _ q726)
   let q728 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 81920000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q686 + q724 + q717
   have q729 := HeckeWeil.Money.payScale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997990808324 6931 q728 (q687 + q724 + q717) 1 (HeckeWeil.Money.payLeft _ _ _ q717 _ q727)
   have q730 := HeckeWeil.Money.payLeaf 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979911841830000 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979908083240000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q731 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q533 _ q730)
   have q732 := HeckeWeil.Money.payLeft _ _ _ q717 _ (HeckeWeil.Money.payLeft _ _ _ q724 _ q731)
   let q733 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 16383999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999959819925070000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q533) + q724 + q717
   have q734 := HeckeWeil.Money.payScale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997990808324 10000 q728 q733 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q732
   have q737 := HeckeWeil.Money.payLeaf 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979908943400000 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979910981670000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q738 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q533 _ q737)
   have q739 := HeckeWeil.Money.payLeft _ _ _ q717 _ (HeckeWeil.Money.payLeft _ _ _ q724 _ q738)
   let q740 := HeckeWeil.Money.scale 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979908943400000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q533
   let q741 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 81920000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q740 + q724 + q717
   have q742 := HeckeWeil.Money.payScale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997991098167 10000 q741 q733 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q739
   have q743 := HeckeWeil.Money.payLeaf 0 5678694399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1
   have q744 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q743
   have q745 := HeckeWeil.Money.payLeft _ _ _ q724 _ (HeckeWeil.Money.payLeft _ _ _ q740 _ q744)
   let q746 := HeckeWeil.Money.scale 5678694399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q740
   let q747 := q746 + q724
   have q748 := HeckeWeil.Money.payScale 819199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997991098167 6932 q741 (q747 + q717) 1 (HeckeWeil.Money.payLeft _ _ _ q717 _ q745)
   have q749 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ q598
   have q750 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q749
   have q751 := HeckeWeil.Money.payRight _ _ _ q747 _ (HeckeWeil.Money.payRight _ _ _ q716 _ q750)
   have q752 := HeckeWeil.Money.payRight _ _ _ q746 _ (@HeckeWeil.Money.payLeft 81920000 q698 _ q723 q218 (@HeckeWeil.Money.payLeft 81920000 _ q554 q697 q218 (@HeckeWeil.Money.payLeaf 1556480000 81920000 q218)))
   have q753 := HeckeWeil.Money.payLeft _ _ _ (q716 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))) _ q752
   have q754 := HeckeWeil.Money.payRight _ _ _ q715 _ (@HeckeWeil.Money.payRight 40960000 q548 _ q547 q206 (@HeckeWeil.Money.payRight 40960000 q393 _ q291 q206 (@HeckeWeil.Money.payLeaf 40960000 40960000 q206)))
   have q755 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ q754
   have q756 := HeckeWeil.Money.payRight _ _ _ (q746 + (q554 + q697 + q723)) _ q755
   have q757 := HeckeWeil.Money.payRight _ _ _ q746 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q723 q200 (@HeckeWeil.Money.payRight 40960000 q697 _ q554 q200 (@HeckeWeil.Money.payRight 40960000 q411 q541 q696 q200
     (HeckeWeil.Money.payLeaf 0 40960000 q200))))
   let q758 := q715 + q549
   let q759 := q758 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   let q763 := q554 + (q696 + q541)
   have q764 := HeckeWeil.Money.payRight _ _ _ q763 _ (@HeckeWeil.Money.payRight 40960000 q539 _ q535 q538 (@HeckeWeil.Money.payRight 40960000 _ _ q537 q538 (HeckeWeil.Money.payLeaf 40960000 40960000 q538)))
   have q765 := HeckeWeil.Money.payLeft _ _ _ q759 _ (HeckeWeil.Money.payRight _ _ _ q746 _ q764)
   have q766 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q609
   have q767 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q766
   have q768 := HeckeWeil.Money.payRight _ _ _ (q746 + (q763 + q540)) _ (HeckeWeil.Money.payRight _ _ _ q758 _ q767)
   have q770 := HeckeWeil.Money.payLeft _ _ _ q540 _ (@HeckeWeil.Money.payRight 40960000 q542 _ q554 q193 (@HeckeWeil.Money.payLeft 40960000 q416 q696 q541 q193 (@HeckeWeil.Money.payLeaf 40960000 40960000 q193)))
   let q771 := q758 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   have q772 := HeckeWeil.Money.payLeft _ _ _ q771 _ (HeckeWeil.Money.payRight _ _ _ q746 _ q770)
   have q773 := HeckeWeil.Money.payLeaf 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979908943400000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q774 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5678694399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q533 _ q773)
   have q775 := HeckeWeil.Money.payLeft _ _ _ q771 _ (HeckeWeil.Money.payLeft _ _ _ q555 _ q774)
   let q776 := HeckeWeil.Money.scale 5678694399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979908984360000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q533) + q555
   have q777 := HeckeWeil.Money.payScale 40960000 1 (q746 + q555 + q771) (q776 + q771) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q775
   have q778 := HeckeWeil.Money.payLeft _ _ _ q549 _ (@HeckeWeil.Money.payLeft 40960000 _ q545 q361 q509 (@HeckeWeil.Money.payLeaf 0 40960000 q509))
   have q779 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ q778
   have q780 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q777 (HeckeWeil.Money.payRight _ _ _ q776 _ q779)
   have q781 := HeckeWeil.Money.payLeaf 860160000 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q782 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ q781
   have q783 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q782
   have q784 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ q783
   have q785 := HeckeWeil.Money.payRight _ _ _ q776 _ (HeckeWeil.Money.payRight _ _ _ q550 _ q784)
   let q786 := q776 + q551
   have q787 := HeckeWeil.Money.payScale 210000 4096 q786 (q776 + (q550 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 163840000 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 1720320000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) q785
   have q788 := HeckeWeil.Money.payLeaf 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979908984360000 1997310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q789 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5678694399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999986074292493644 1 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q533 _ q788)
   have q790 := HeckeWeil.Money.payLeft _ _ _ q551 _ (HeckeWeil.Money.payLeft _ _ _ q555 _ q789)
   have q791 := HeckeWeil.Money.payScale 210000 9511 q786 q556 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q790
   have q796 := fun (q508 : q193 ≤ HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q509) (q510 : q193 = q202) (q511 : q206 ≤ q200) (q512 : q206 = q209) (q513 : 0 < q89) (q514 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q218) (q515 : HeckeWeil.Money.scale 4096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q516 : Real.log (HeckeWeil.Money.NormLemma.qp 3124 0) = HeckeWeil.Money.scale 5 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log 1) (q517 : Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0) = HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     (q518 : Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) (q519 : Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0) = HeckeWeil.Money.scale 21 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)) (q520 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q521 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q522 : Real.log 1 = 0) (q523 : 0 < s)
     (q524 : q13 ≤ HeckeWeil.Money.NormLemma.qp 999999999999999999999 0) (q525 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q526 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q527 : q208 = -q229) (q528 : q229 = HeckeWeil.Money.scale 7 q218) (q529 : q530 = HeckeWeil.Money.scale 31 q218) (q531 : q201 = HeckeWeil.Money.scale 40 q218) => have q562 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q557 q561
     (HeckeWeil.Money.flipEq _ _ q531) :); have q572 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q551 _ q566) q571 (HeckeWeil.Money.weakenEq _ _ q529) :); have q579 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q570 _ q573) q578 (HeckeWeil.Money.weakenEq _ _ q528) :); have q582 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 40960000 _ _ q229
     (@HeckeWeil.Money.payRight 40960000 q575 q551 q577 q229 q573)) (HeckeWeil.Money.payRight _ _ _ q577 _ q581) (HeckeWeil.Money.flipEq _ _ q527) :); have q595 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q590 q594
     (@HeckeWeil.Money.flipEq _ _ q526) :); have q596 := (HeckeWeil.Money.stepLL _ _ _ q579 (HeckeWeil.Money.stepLL _ _ _ q582 q595) :); have q597 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q562 q572) q596 :);
     have q602 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q587 _ q593) q601 (@HeckeWeil.Money.flipEq _ _ q525) :); have q607 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q606 (@HeckeWeil.Money.payZero 163840000 _)
     (HeckeWeil.Money.weakenEq _ _ q522) :); have q627 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q614 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q621 q626) (@HeckeWeil.Money.weakenEq _ _ q519) :); have q628 := (HeckeWeil.Money.stepLL _ _ _ q602
     (HeckeWeil.Money.stepLL _ _ _ q607 q627) :); have q639 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q626 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q633 q638) (@HeckeWeil.Money.weakenEq _ _ q518) :);
     have q654 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q642 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q648 q653) (@HeckeWeil.Money.weakenEq _ _ q517) :); have q670 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q659
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q666 q669) (@HeckeWeil.Money.weakenEq _ _ q516) :); have q671 := (HeckeWeil.Money.stepLL _ _ _ q639 (HeckeWeil.Money.stepLL _ _ _ q654 q670) :); have q672 := (HeckeWeil.Money.stepLL _ _ _ q597
     (HeckeWeil.Money.stepLL _ _ _ q628 q671) :); have q683 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q680 (HeckeWeil.Money.payRight _ _ _ q676 _ q682) (HeckeWeil.Money.flipEq _ _ q512) :); have q695 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q692
     (HeckeWeil.Money.payLeft _ _ _ q690 _ q694) (HeckeWeil.Money.flipEq _ _ q510) :); have q760 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q756 (HeckeWeil.Money.payLeft _ _ _ q759 _ q757) q511 :); have q761 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q751 q753 q514) q760 :); have q762 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q742 q748 q520) q761 :); have q792 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q772 q780 q508) (HeckeWeil.Money.payLe _ _ _ _ _ _ q787 q791 q515) :); have q795 := (fun (q532 : 0 < q13) => have q708 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q690 _ q701) q707 (@HeckeWeil.Money.weakenEq q536 _ (@HeckeWeil.Money.DB.mulLogP q89 q13 (@HeckeWeil.Money.DB.mulPP q89 q13 q513 q532))) :); have q720 := (HeckeWeil.Money.DB.mulPP _ _ q523
     (HeckeWeil.Money.DB.mulPP _ _ q513 q532) :); have q721 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q720) :); have q722 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q710 _ q709) q719 q721 :); have q735 := (HeckeWeil.Money.stepLT _ _ _ q722 (HeckeWeil.Money.payLt _ _ _ _ _ _ q729 q734 q521) :); have q736 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q683 q695) (HeckeWeil.Money.stepLT _ _ _ q708 q735) :); have q769 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q765 q768 (HeckeWeil.Money.DB.logPosLe _ _ q532 q524) :);
     have q793 := (HeckeWeil.Money.stepTL _ _ _ q762 (HeckeWeil.Money.stepLL _ _ _ q769 q792) :); have q794 := (HeckeWeil.Money.stepLT _ _ _ q672 (HeckeWeil.Money.stepTT _ _ _ q736 q793) :); (HeckeWeil.Money.crash _ q794 :) :);
     (HeckeWeil.Money.refuteLt _ _ q795 :)
   have q797 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame q54 15) q105
   have q798 := HeckeWeil.Money.LogConst.splitLog 152587890624 3124 3 4 rfl
   have q799 := HeckeWeil.Money.LogConst.splitLog 476837158203124 152587890624 1 3124 rfl
   have q800 := HeckeWeil.Money.LogConst.splitLog 999999999999999999999 1 21 476837158203124 rfl
   have q801 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 20)
   have q802 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 20
   have q803 := HeckeWeil.Money.NormLemma.qp_pow 9 0 21 999999999999999999999 0 rfl
   have q804 := HeckeWeil.Money.NormLemma.tr _ _ _ q801 (HeckeWeil.Money.NormLemma.tr _ _ _ q802 q803)
   have q805 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 21) q804
   have q806 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q805
   have q807 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)
   have q808 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 21) (HeckeWeil.Money.NormLemma.tr _ _ _ q806 q807)
   have q809 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q13) q808
   have q812 := fun (q83 : ¬q86 < q87) => have q189 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q188 q83) :); have q503 := (HeckeWeil.Money.protectCut _ q153 (HeckeWeil.Money.NormLemma.rr q125) q189
     (HeckeWeil.Money.protectCut _ q198 q502 q117) :); have q504 := (HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ q131 _ (@HeckeWeil.Money.Bridge.dyadic _ q91 _ (@HeckeWeil.Money.Bridge.right q91) 1) q117 q503 :);
     have q505 := (HeckeWeil.Money.protectCut _ q96 q504 (HeckeWeil.Money.relax _ _ hs) :); have q810 := (HeckeWeil.Money.protectCut _ q796 (@HeckeWeil.Money.Bridge.cmpLe _ q127 q193 (@HeckeWeil.Money.Bridge.right q127) _ q131 _
     (@HeckeWeil.Money.Bridge.dyadic _ q91 q509 (@HeckeWeil.Money.Bridge.right q91) 1) q117 q503) (HeckeWeil.Money.DB.mulLogP _ _ q117) q493 q494 q797 (@HeckeWeil.Money.DB.logPosLe _ q54 (@Real.exp_pos _) q104) q498
     (HeckeWeil.Money.LogConst.splitLog 3124 4 5 0 rfl) q798 q799 q800 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one hs (HeckeWeil.Money.Translate.yes _ _ q809 hi) (@Real.log_exp _) q501 (Real.log_inv q97)
     (HeckeWeil.Money.DB.powLog q54 7) (HeckeWeil.Money.DB.powLog q54 31) (HeckeWeil.Money.DB.powLog q54 40) :); (HeckeWeil.Money.badPair _ _ q505 (HeckeWeil.Money.DB.mulNB _ _ q507 q810) :)
   have q813 := @id (q14 + (cutoff + cutoff) * q85 < q87) (Classical.byContradiction q812)
   have q815 := fun (q1 : ¬∃ t ∈ I, AheadV q2 s (z t) fun i b => c i b t) => have q39 := (fun (q26 : ℝ) (q27 : q26 ∈ I) =>
     have q29 := ((by linarith : (q2 * s + width * ∑ i, ∑ b, c i b q26 - Nat.cast n * z q26 + (Nat.cast n * z q26 - width * ∑ i, ∑ b, c i b q26 - q2 * s) = 0)) :); have q34 := (Eq.mp (Eq.trans (propext q30) (forall_congr q33)) q1 _ q27 :);
     have q35 := (@Mathlib.Tactic.Linarith.sub_neg_of_lt _ _ _ Real.instIsOrderedRing _ _ (lt_of_not_ge q34) :); have q38 := (fun (q28 : q2 * s + width * ∑ i, ∑ b, c i b q26 < Nat.cast n * z q26) =>
     have q36 := (@Mathlib.Tactic.Linarith.add_neg _ _ _ Real.instIsStrictOrderedRing _ _ (@Mathlib.Tactic.Linarith.sub_neg_of_lt ℝ _ _ Real.instIsOrderedRing _ _ q28) q35 :); have q37 := (Eq.mp (@congrArg _ Prop _ _ (fun _a =>
     _a < 0) q29) q36 :); (Mathlib.Tactic.Linarith.lt_irrefl q37 :) :); (le_of_not_gt q38 :) :); have q40 := (@setIntegral_mono_on _ _ _ _ _ _ Real.instIsOrderedAddMonoid q20 _ _ _ _ (@instClosedIciTopology _ _ _ q21) q22
     (@Integrable.add _ _ _ _ _ _ q25 _ _ q16 q17) hm q39 :); have q46 := (Eq.mp q45 (Eq.mp q44 (Eq.mp q18 (Eq.mp q42 q40))) :); have q82 := (LE.le.trans (Eq.mp q49 (Eq.mp q15 (Eq.mp q48 q46))) q81 :); (not_lt_of_ge q82 (@id
     (q14 + width * q85 < q87) q813) :)
   exact Classical.byContradiction q815)

end Assembly
end OAI.NumberTheory.ShaFiniteness
