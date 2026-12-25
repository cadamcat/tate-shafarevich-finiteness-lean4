-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.ImageMatch
public import OAI.NumberTheory.ShaFiniteness.Arch.Pass

/- Modified from ShaFiniteness.Arch.ImageTor; see also credits in ShaFiniteness. -/

/-!
# Torsion transmission of image flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj ParamV ProbabilityTheory Photon Jets

variable [FlagTheory.{1}]
    {u : ParamV} {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s)) (J : ArchKitV D.arena)

def torStepV (u : ParamV) := 1 / u.L^2

namespace Canvas

omit [FlagTheory] in
lemma tor_fractureV {k : ℕ} {C : ℝ} (hk' : seedGridV u ≤ k) (hC : 0 < C) :
    fractureV u k C (torRadiusV u C) ≤ torFluxV u := by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 : ℝ := Nat.cast (R u)
                                                         let q3 := Real.log q2
                                                         let q4 := HeckeWeil.Money.scale 2048 q3
                                                         let q5 := q4 + HeckeWeil.Money.scale 2138998 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         let q6 := Real.log (Nat.cast (Param.r u.base))
                                                         let q7 := Real.log q6
                                                         let q8 := HeckeWeil.Money.scale 331776 q7
                                                         let q9 := q5 + (HeckeWeil.Money.scale 32358402404889 (Real.log 1) + q8)
                                                         let q10 := HeckeWeil.Money.NormLemma.qp 99 0 * q6
                                                         let q11 := Real.log q10
                                                         let q12 := HeckeWeil.Money.scale 819200 q11 + HeckeWeil.Money.scale 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                         let q13 := q10 ^ 30
                                                         let q14 := Real.log q13⁻¹
                                                         let q15 := q10 ^ 400
                                                         let q16 := Real.log q15
                                                         let q17 := HeckeWeil.Money.scale 2048 q16
                                                         let q18 := HeckeWeil.Money.scale 16384 q14 + q17
                                                         let q19 := Real.log q13
                                                         have q20 := HeckeWeil.Money.payLeft _ _ _ q18 _ (HeckeWeil.Money.payLeaf 0 16384 q19)
                                                         have q21 := HeckeWeil.Money.payRight _ _ _ q9 _ (HeckeWeil.Money.payRight _ _ _ q12 _ q20)
                                                         let q22 := Real.log (C * q2)
                                                         let q23 := HeckeWeil.Money.scale 2048 q22 + HeckeWeil.Money.scale 2048 (Real.log C)
                                                         let q24 := q15 * (C * q2)
                                                         let q25 := Real.log q24
                                                         let q26 := HeckeWeil.Money.scale 2048 q25
                                                         let q27 := q24⁻¹
                                                         let q28 := Real.log q27
                                                         let q29 := HeckeWeil.Money.scale 2048 q28
                                                         let q30 := q27 * C
                                                         let q31 := Real.log q30
                                                         let q32 := HeckeWeil.Money.scale 2048 q31
                                                         let q33 := q23 + (q26 + (q29 + q32))
                                                         let q34 : ℝ := Nat.cast u.dim
                                                         let q35 := q2 * q34
                                                         let q36 := HeckeWeil.Money.scale 2048 (Real.log q35)
                                                         let q37 := HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + q36
                                                         let q38 : ℝ := (Nat.cast k)⁻¹
                                                         let q39 := HeckeWeil.Money.NormLemma.qp 2 0 * q38
                                                         let q40 := q30 + q39
                                                         let q41 := q40 * q35
                                                         let q42 := Real.log q41
                                                         let q43 := HeckeWeil.Money.scale 2048 q42
                                                         let q44 := Real.log q40
                                                         let q45 := HeckeWeil.Money.scale 2048 q44
                                                         let q46 := q43 + q45
                                                         let q47 := HeckeWeil.Money.scale 32358400000000 (Real.log q34) + q46
                                                         let q48 := q37 + q47
                                                         let q49 := q33 + q48
                                                         let q50 := HeckeWeil.Money.NormLemma.qp 17 0 * q41
                                                         let q51 := Real.log q50
                                                         let q52 := HeckeWeil.Money.scale 2048 q51
                                                         let q53 := √q50
                                                         let q54 := Real.log q53
                                                         let q55 := HeckeWeil.Money.scale 4096 q54
                                                         let q56 := √q53
                                                         let q57 := Real.log q56
                                                         let q58 := HeckeWeil.Money.scale 8192 q57
                                                         let q59 := q55 + q58
                                                         let q60 := q52 + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 17 0)) + q59
                                                         let q61 := √q6
                                                         let q62 := Real.log q61
                                                         let q63 := q61⁻¹
                                                         let q64 := Real.log q63
                                                         let q65 := HeckeWeil.Money.scale 8192 q64
                                                         let q66 := q63 * q6
                                                         let q67 := HeckeWeil.Money.scale 8192 (Real.log q66)
                                                         let q68 := q56 * q66
                                                         let q69 := Real.log q68
                                                         let q70 := HeckeWeil.Money.scale 8192 q69
                                                         let q71 := HeckeWeil.Money.NormLemma.qp 1599 0 * q68
                                                         let q72 := Real.log q71
                                                         let q73 := q67 + (q70 + HeckeWeil.Money.scale 8192 q72)
                                                         let q74 := HeckeWeil.Money.scale 8192 q62 + q65 + q73
                                                         let q75 := q60 + q74
                                                         let q76 := √q71
                                                         let q77 := Real.log q76
                                                         let q78 := HeckeWeil.Money.scale 16384 q77
                                                         let q79 := HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 1599 0)) + q78
                                                         let q80 : ℝ := Nat.cast u.base.t
                                                         let q81 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q80
                                                         let q82 := Real.log q81
                                                         let q83 := HeckeWeil.Money.scale 323584 q82
                                                         let q84 := Real.log q80
                                                         let q85 := q83 + HeckeWeil.Money.scale 323584 q84
                                                         let q86 := HeckeWeil.Money.scale 2079257 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q85
                                                         let q87 := q79 + q86
                                                         let q88 := q80 ^ HeckeWeil.Money.NormLemma.qp 0 99999999
                                                         let q89 := Real.log q88
                                                         let q90 := HeckeWeil.Money.scale 32358400000000 q89
                                                         let q91 := q90 + HeckeWeil.Money.scale 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8192 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 327680 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                         let q92 := q87 + q91
                                                         let q93 := q75 + q92
                                                         have q94 := HeckeWeil.Money.payLeft _ _ _ q93 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q21)
                                                         let q95 := HeckeWeil.Money.scale 0 q19 + q18
                                                         have q96 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 819200 491520 q11)
                                                         have q97 := HeckeWeil.Money.payRight _ _ _ q9 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q96)
                                                         have q98 := HeckeWeil.Money.payLeft _ _ _ q93 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q97)
                                                         let q99 := HeckeWeil.Money.scale 1310720 q11 + HeckeWeil.Money.scale 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                         have q100 := HeckeWeil.Money.payScale 16384 30 (q9 + (q12 + q95) + q49 + q93) (q9 + (q99 + q95) + q49 + q93) q11 q98
                                                         have q101 := HeckeWeil.Money.payLe _ _ _ _ _ _ q94 q100 (@HeckeWeil.Money.weakenEq q19 _ (@HeckeWeil.Money.DB.powLog q10 30))
                                                         have q102 := HeckeWeil.Money.payLeft _ _ _ q93 _ (@HeckeWeil.Money.payLeft 16384 _ _ q49 q19 (@HeckeWeil.Money.payRight 16384 _ _ q9 q19
                                                           (@HeckeWeil.Money.payRight 16384 q95 _ q99 q19 q20)))
                                                         let q103 := HeckeWeil.Money.scale 16384 q19
                                                         have q104 := HeckeWeil.Money.payRight _ _ _ q103 _ (@HeckeWeil.Money.payLeft 16384 _ _ q17 q14 (@HeckeWeil.Money.payLeaf 16384 16384 q14))
                                                         have q105 := HeckeWeil.Money.payRight _ _ _ q9 _ (HeckeWeil.Money.payRight _ _ _ q99 _ q104)
                                                         have q106 := HeckeWeil.Money.payLeft _ _ _ q93 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q105)
                                                         have q107 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q102) q106 (@HeckeWeil.Money.flipEq q14 _ (@Real.log_inv q13))
                                                         let q108 := HeckeWeil.Money.scale 32768 q14
                                                         let q109 := q103 + (q108 + q17)
                                                         have q110 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 491520 819200 q11)
                                                         have q111 := HeckeWeil.Money.payRight _ _ _ q9 _ (HeckeWeil.Money.payLeft _ _ _ q109 _ q110)
                                                         have q112 := HeckeWeil.Money.payLeft _ _ _ q93 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q111)
                                                         let q113 := HeckeWeil.Money.scale 491520 q11
                                                         let q114 := q113 + HeckeWeil.Money.scale 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                         have q115 := HeckeWeil.Money.payScale 2048 400 (q9 + (q114 + q109) + q49 + q93) (q9 + (q99 + q109) + q49 + q93) q11 q112
                                                         have q116 := HeckeWeil.Money.payRight _ _ _ q114 _ (@HeckeWeil.Money.payRight 2048 _ _ q103 q16 (@HeckeWeil.Money.payRight 2048 q17 _ q108 q16
                                                           (@HeckeWeil.Money.payLeaf 2048 2048 q16)))
                                                         have q117 := HeckeWeil.Money.payLeft _ _ _ q49 _ (HeckeWeil.Money.payRight _ _ _ q9 _ q116)
                                                         have q118 := HeckeWeil.Money.payLe _ _ _ _ _ _ q115 (HeckeWeil.Money.payLeft _ _ _ q93 _ q117) (@HeckeWeil.Money.flipEq q16 _ (@HeckeWeil.Money.DB.powLog q10 400))
                                                         have q119 := HeckeWeil.Money.payRight _ _ _ q23 _ (@HeckeWeil.Money.payRight 2048 _ _ q26 q28 (@HeckeWeil.Money.payLeft 2048 _ q29 q32 q28 (@HeckeWeil.Money.payLeaf 0 2048 q28)))
                                                         let q120 := HeckeWeil.Money.scale 4096 q16
                                                         let q121 := q103 + (q108 + q120)
                                                         let q122 := q114 + q121
                                                         let q123 := q9 + q122
                                                         have q124 := HeckeWeil.Money.payRight _ _ _ q123 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q119)
                                                         let q125 := HeckeWeil.Money.scale 0 q28 + q32
                                                         have q126 := HeckeWeil.Money.payLeft _ _ _ q125 _ (HeckeWeil.Money.payLeaf 0 2048 q25)
                                                         have q127 := HeckeWeil.Money.payLeft _ _ _ q48 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q126)
                                                         have q128 := HeckeWeil.Money.payLeft _ _ _ q93 _ (HeckeWeil.Money.payRight _ _ _ q123 _ q127)
                                                         have q129 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q93 _ q124) (HeckeWeil.Money.payNeg _ _ _ _ q128) (@HeckeWeil.Money.weakenEq q28 _ (@Real.log_inv q24))
                                                         have q130 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q101 q107) (HeckeWeil.Money.stepLL _ _ _ q118 q129)
                                                         have q131 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192 q62) _ (HeckeWeil.Money.payLeaf 0 8192 q64)
                                                         have q132 := HeckeWeil.Money.payRight _ _ _ q60 _ (HeckeWeil.Money.payLeft _ _ _ q73 _ q131)
                                                         let q133 := HeckeWeil.Money.scale 0 q25 + q125
                                                         let q134 := q23 + q133
                                                         let q135 := q134 + q48
                                                         let q136 := q123 + q135
                                                         have q137 := HeckeWeil.Money.payRight _ _ _ q136 _ (HeckeWeil.Money.payLeft _ _ _ q92 _ q132)
                                                         have q138 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q64) _ (HeckeWeil.Money.payLeaf 0 8192 q62)
                                                         have q139 := HeckeWeil.Money.payRight _ _ _ q60 _ (HeckeWeil.Money.payLeft _ _ _ q73 _ q138)
                                                         have q140 := HeckeWeil.Money.payRight _ _ _ q136 _ (HeckeWeil.Money.payLeft _ _ _ q92 _ q139)
                                                         have q141 := HeckeWeil.Money.payLe _ _ _ _ _ _ q137 (HeckeWeil.Money.payNeg _ _ _ _ q140) (@HeckeWeil.Money.weakenEq q64 _ (@Real.log_inv q61))
                                                         have q142 := HeckeWeil.Money.payLeaf 32358402404889 32358400638976 (Real.log 1)
                                                         have q143 := HeckeWeil.Money.payRight _ _ _ q5 _ (HeckeWeil.Money.payLeft _ _ _ q8 _ q142)
                                                         have q144 := HeckeWeil.Money.payLeft _ _ _ q135 _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q143)
                                                         let q145 := HeckeWeil.Money.scale 0 q62
                                                         let q146 := q145 + HeckeWeil.Money.scale 0 q64
                                                         let q147 := q146 + q73
                                                         let q148 := q60 + q147
                                                         have q149 := HeckeWeil.Money.payLeft _ _ _ (q148 + q92) _ q144
                                                         have q150 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 32358400638976 _) q149 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                         have q151 := HeckeWeil.Money.payLeft _ _ _ q91 _ (@HeckeWeil.Money.payLeft 8192 _ q79 q86 _ (@HeckeWeil.Money.payLeft 8192 _ _ q78 _ (@HeckeWeil.Money.payLeaf 0 8192 _)))
                                                         let q152 := HeckeWeil.Money.scale 64716803043865 (Real.log 1) + q8
                                                         let q153 := q5 + q152 + q122 + q135
                                                         have q154 := HeckeWeil.Money.payRight _ _ _ q153 _ (HeckeWeil.Money.payRight _ _ _ q148 _ q151)
                                                         let q155 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1599 0)) + q78
                                                         let q156 := q155 + q86
                                                         have q157 := HeckeWeil.Money.payLeaf 327680 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q158 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 2048 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q90 _ q157)
                                                         have q159 := HeckeWeil.Money.payRight _ _ _ q148 _ (HeckeWeil.Money.payRight _ _ _ q156 _ q158)
                                                         let q160 := q90 + HeckeWeil.Money.scale 335872 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         let q161 := q156 + (q160 + (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 2048 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q162 := q148 + q161
                                                         let q163 := q153 + q162
                                                         have q164 := HeckeWeil.Money.payScale 8192 1 (q153 + (q148 + (q156 + q91))) q163 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q153 _ q159)
                                                         have q165 := HeckeWeil.Money.payLeaf 8192 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))
                                                         have q166 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 327680 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))) _ q165
                                                         have q167 := HeckeWeil.Money.payRight _ _ _ q156 _ (HeckeWeil.Money.payRight _ _ _ q160 _ q166)
                                                         have q168 := HeckeWeil.Money.payRight _ _ _ q153 _ (HeckeWeil.Money.payRight _ _ _ q148 _ q167)
                                                         have q169 := HeckeWeil.Money.payLe _ _ _ _ _ _ q154 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q164 q168) (@HeckeWeil.Money.weakenEq _ _
                                                           (@HeckeWeil.Money.LogConst.splitLog 1599 24 1 63 rfl))
                                                         have q170 := HeckeWeil.Money.payLeft _ _ _ q122 _ (@HeckeWeil.Money.payLeft 49152 q5 _ q152 _ (@HeckeWeil.Money.payRight 49152 _ _ q4 _ (@HeckeWeil.Money.payLeaf 2138998 49152 _)))
                                                         have q171 := HeckeWeil.Money.payLeft _ _ _ q162 _ (HeckeWeil.Money.payLeft _ _ _ q135 _ q170)
                                                         let q172 := q4 + HeckeWeil.Money.scale 2188150 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q173 := HeckeWeil.Money.payScale 8192 6 q163 (q172 + q152 + q122 + q135 + q162) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q171
                                                         have q174 := HeckeWeil.Money.payLeft _ _ _ q122 _ (@HeckeWeil.Money.payRight 8192 q152 _ q172 _ (@HeckeWeil.Money.payLeft 8192 _ _ q8 _
                                                           (@HeckeWeil.Money.payLeaf 64716803043865 8192 _)))
                                                         have q175 := HeckeWeil.Money.payLeft _ _ _ q162 _ (HeckeWeil.Money.payLeft _ _ _ q135 _ q174)
                                                         have q176 := HeckeWeil.Money.payLe _ _ _ _ _ _ q168 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q173 q175) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 63 1 6 0 rfl))
                                                         have q177 := HeckeWeil.Money.payLeaf 0 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 17 0))
                                                         have q178 := HeckeWeil.Money.payLeft _ _ _ q59 _ (HeckeWeil.Money.payRight _ _ _ q52 _ q177)
                                                         have q179 := HeckeWeil.Money.payLeft _ _ _ q161 _ (HeckeWeil.Money.payLeft _ _ _ q147 _ q178)
                                                         let q180 := HeckeWeil.Money.scale 64716803052057 (Real.log 1) + q8
                                                         let q181 := q172 + q180 + q122 + q135
                                                         have q182 := HeckeWeil.Money.payLeft _ _ _ q122 _ (@HeckeWeil.Money.payLeft 2048 q172 _ q180 _ (@HeckeWeil.Money.payRight 2048 _ _ q4 _ (@HeckeWeil.Money.payLeaf 2188150 2048 _)))
                                                         let q183 := q52 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 17 0))
                                                         let q184 := q183 + q59 + q147
                                                         let q185 := q184 + q161
                                                         have q186 := HeckeWeil.Money.payLeft _ _ _ q185 _ (HeckeWeil.Money.payLeft _ _ _ q135 _ q182)
                                                         let q187 := q4 + HeckeWeil.Money.scale 2190198 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         let q188 := q187 + q180 + q122
                                                         let q189 := q188 + q135
                                                         let q190 := q189 + q185
                                                         have q191 := HeckeWeil.Money.payScale 2048 1 (q181 + q185) q190 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q186
                                                         have q192 := HeckeWeil.Money.payLeaf 2048 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0))
                                                         have q193 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q192
                                                         have q194 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ q193
                                                         have q195 := HeckeWeil.Money.payRight _ _ _ q156 _ (HeckeWeil.Money.payRight _ _ _ q160 _ q194)
                                                         have q196 := HeckeWeil.Money.payRight _ _ _ q189 _ (HeckeWeil.Money.payRight _ _ _ q184 _ q195)
                                                         have q197 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q181 _ q179) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q191 q196) (@HeckeWeil.Money.weakenEq _ _
                                                           (@HeckeWeil.Money.LogConst.splitLog 17 1 1 8 rfl))
                                                         have q198 := HeckeWeil.Money.stepLL _ _ _ q169 (HeckeWeil.Money.stepLL _ _ _ q176 q197)
                                                         have q199 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q141 q150) q198
                                                         have q200 := HeckeWeil.Money.payRight _ _ _ q134 _ (@HeckeWeil.Money.payLeft 4096 q37 _ q47 _ (@HeckeWeil.Money.payLeft 4096 _ _ q36 _ (@HeckeWeil.Money.payLeaf 4096 4096 _)))
                                                         have q201 := HeckeWeil.Money.payLeft _ _ _ q185 _ (HeckeWeil.Money.payRight _ _ _ q188 _ q200)
                                                         let q202 := HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + q36
                                                         let q203 := q202 + q47
                                                         let q204 := q134 + q203
                                                         have q205 := HeckeWeil.Money.payScale 2048 2 q190 (q188 + q204 + q185) (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) q201
                                                         have q206 := HeckeWeil.Money.payLeft _ _ _ q122 _ (@HeckeWeil.Money.payRight 2048 q180 _ q187 _ (@HeckeWeil.Money.payLeft 2048 _ _ q8 _
                                                           (@HeckeWeil.Money.payLeaf 64716803052057 2048 _)))
                                                         have q207 := HeckeWeil.Money.payLeft _ _ _ q185 _ (HeckeWeil.Money.payLeft _ _ _ q204 _ q206)
                                                         have q208 := HeckeWeil.Money.payLe _ _ _ _ _ _ q196 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q205 q207) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 8 2 2 0 rfl))
                                                         have q209 := HeckeWeil.Money.payLeaf 8192 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q210 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 2048 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q90 _ q209)
                                                         have q211 := HeckeWeil.Money.payRight _ _ _ q184 _ (HeckeWeil.Money.payRight _ _ _ q156 _ q210)
                                                         let q212 := q187 + (HeckeWeil.Money.scale 64716803054105 (Real.log 1) + q8)
                                                         let q213 := q212 + q122 + q204
                                                         let q214 := q90 + HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         let q215 := q184 + (q156 + (q214 + (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 2048 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
                                                         have q216 := HeckeWeil.Money.payScale 327680 1 (q213 + q215) (q213 + (q184 + (q156 + (q160 + (HeckeWeil.Money.scale 8192 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 0 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0)))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q213 _ q211)
                                                         have q217 := HeckeWeil.Money.payLeaf 0 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                         have q218 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0))) _ q217
                                                         have q219 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ q218
                                                         have q220 := HeckeWeil.Money.payRight _ _ _ q156 _ (HeckeWeil.Money.payRight _ _ _ q160 _ q219)
                                                         have q221 := HeckeWeil.Money.payRight _ _ _ q213 _ (HeckeWeil.Money.payRight _ _ _ q184 _ q220)
                                                         have q222 := HeckeWeil.Money.payRight _ _ _ q212 _ (@HeckeWeil.Money.payLeft 327680 q114 _ q121 _ (@HeckeWeil.Money.payRight 327680 _ _ q113 _
                                                           (@HeckeWeil.Money.payLeaf 327680 327680 _)))
                                                         have q223 := HeckeWeil.Money.payLeft _ _ _ q215 _ (HeckeWeil.Money.payLeft _ _ _ q204 _ q222)
                                                         have q224 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q216 q221) q223 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                                         let q225 := q113 + HeckeWeil.Money.scale 655360 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q121
                                                         have q226 := HeckeWeil.Money.payLeaf 1534838 655360 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         let q227 := HeckeWeil.Money.scale 64716802726425 (Real.log 1) + q8
                                                         have q228 := HeckeWeil.Money.payLeft _ _ _ q227 _ (HeckeWeil.Money.payRight _ _ _ q4 _ q226)
                                                         have q229 := HeckeWeil.Money.payLeft _ _ _ q204 _ (HeckeWeil.Money.payLeft _ _ _ q225 _ q228)
                                                         let q230 := q4 + HeckeWeil.Money.scale 1534838 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         let q231 := q230 + q227 + q225
                                                         let q232 := q231 + q204
                                                         have q233 := HeckeWeil.Money.payScale 327680 2 (q232 + q215) (q187 + q227 + q225 + q204 + q215) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           (HeckeWeil.Money.payLeft _ _ _ q215 _ q229)
                                                         have q234 := HeckeWeil.Money.payLeft _ _ _ q225 _ (@HeckeWeil.Money.payRight 327680 q227 _ q187 _ (@HeckeWeil.Money.payLeft 327680 _ _ q8 _
                                                           (@HeckeWeil.Money.payLeaf 64716802726425 327680 _)))
                                                         have q235 := HeckeWeil.Money.payLeft _ _ _ q215 _ (HeckeWeil.Money.payLeft _ _ _ q204 _ q234)
                                                         have q236 := HeckeWeil.Money.payRight _ _ _ q232 _ (@HeckeWeil.Money.payRight 327680 _ _ q184 _ (@HeckeWeil.Money.payRight 327680 _ _ q156 _
                                                           (@HeckeWeil.Money.payRight 327680 _ _ q214 _ q219)))
                                                         have q237 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q233 q235) q236 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                         have q238 := HeckeWeil.Money.payLeft _ _ _ q147 _ (@HeckeWeil.Money.payRight 8192 _ q59 q183 q57 (@HeckeWeil.Money.payRight 8192 _ q58 q55 q57 (@HeckeWeil.Money.payLeaf 0 8192 q57)))
                                                         let q239 := q156 + (q214 + (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 2048 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q240 := HeckeWeil.Money.payRight _ _ _ q232 _ (HeckeWeil.Money.payLeft _ _ _ q239 _ q238)
                                                         let q241 := HeckeWeil.Money.scale 0 q57
                                                         have q242 := HeckeWeil.Money.payScale 4096 2 (q232 + (q183 + (q55 + q241) + q147 + q239)) (q232 + (q184 + q239)) q57 q240
                                                         have q243 := HeckeWeil.Money.payLeft _ _ _ q147 _ (@HeckeWeil.Money.payRight 4096 _ _ q183 q54 (@HeckeWeil.Money.payLeft 4096 q55 _ q241 q54 (@HeckeWeil.Money.payLeaf 4096 4096 q54)))
                                                         have q244 := HeckeWeil.Money.payRight _ _ _ q232 _ (HeckeWeil.Money.payLeft _ _ _ q239 _ q243)
                                                         have q245 := HeckeWeil.Money.payLe _ _ _ _ _ _ q242 q244 (@HeckeWeil.Money.weakenEq _ q54 (@HeckeWeil.Money.DB.sqrtLog q53 (@Real.sqrt_nonneg q50)))
                                                         have q246 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q208 q224) (HeckeWeil.Money.stepLL _ _ _ q237 q245)
                                                         have q247 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ (HeckeWeil.Money.payLeaf 0 32358400000000 q89)
                                                         have q248 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 2048 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q247
                                                         let q249 := HeckeWeil.Money.scale 8192 q54
                                                         let q250 := q183 + (q249 + q241)
                                                         let q251 := q250 + q147
                                                         have q252 := HeckeWeil.Money.payRight _ _ _ q251 _ (HeckeWeil.Money.payRight _ _ _ q156 _ q248)
                                                         let q253 := HeckeWeil.Money.scale 0 q89
                                                         let q254 := q253 + HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8192 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 327680 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                         let q255 := q232 + (q251 + (q156 + q254))
                                                         have q256 := HeckeWeil.Money.payScale 323584 100000000 q255 (q232 + (q251 + q239)) q89 (HeckeWeil.Money.payRight _ _ _ q232 _ q252)
                                                         have q257 := HeckeWeil.Money.payRight _ _ _ q83 _ (HeckeWeil.Money.payLeaf 323584 323584 q84)
                                                         have q258 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2079257 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q257
                                                         have q259 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payRight _ _ _ q155 _ q258)
                                                         have q260 := HeckeWeil.Money.payRight _ _ _ q232 _ (HeckeWeil.Money.payRight _ _ _ q251 _ q259)
                                                         let q261 := HeckeWeil.Money.scale 2079257 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q83 + HeckeWeil.Money.scale 647168 q84)
                                                         let q262 := q155 + q261 + q254
                                                         let q263 := q251 + q262
                                                         have q264 := HeckeWeil.Money.payScale 323584 1 q255 (q232 + q263) q84 q260
                                                         have q265 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q80)
                                                         have q266 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 99999999 q265)
                                                         have q267 := HeckeWeil.Money.payLeft _ _ _ q203 _ (@HeckeWeil.Money.payLeft 2048 _ q23 q133 _ (@HeckeWeil.Money.payRight 2048 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 2048 _)))
                                                         let q268 := HeckeWeil.Money.scale 0 q3 + HeckeWeil.Money.scale 1534838 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q227 + q225
                                                         have q269 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payRight _ _ _ q268 _ q267)
                                                         have q270 := HeckeWeil.Money.payLeft _ _ _ q225 _ (@HeckeWeil.Money.payLeft 2048 _ q230 q227 q3 (@HeckeWeil.Money.payLeft 2048 _ q4 _ q3 (@HeckeWeil.Money.payLeaf 0 2048 q3)))
                                                         have q271 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payLeft _ _ _ q204 _ q270)
                                                         have q272 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log C)) _ (HeckeWeil.Money.payLeaf 2048 2048 q22)
                                                         have q273 := HeckeWeil.Money.payLeft _ _ _ q203 _ (HeckeWeil.Money.payLeft _ _ _ q133 _ q272)
                                                         have q274 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payRight _ _ _ q268 _ q273)
                                                         have q275 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr q2)
                                                         have q276 := HeckeWeil.Money.Translate.yes _ _ q275 (And.right (@And.right _ _ (@R_bounds u)))
                                                         have q277 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q276
                                                         have q278 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ hC q277)
                                                         have q279 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q269 q271) q274 (HeckeWeil.Money.flipEq _ _ q278)
                                                         have q280 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q256 q264 q266) q279
                                                         let q281 := HeckeWeil.Money.scale 4096 q22
                                                         let q282 := q281 + HeckeWeil.Money.scale 0 (Real.log C) + q133
                                                         have q283 := HeckeWeil.Money.payRight _ _ _ q282 _ (@HeckeWeil.Money.payLeft 2048 _ q202 q47 _ (@HeckeWeil.Money.payRight 2048 _ q36 _ _ (@HeckeWeil.Money.payLeaf 0 2048 _)))
                                                         have q284 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payRight _ _ _ q268 _ q283)
                                                         have q285 := HeckeWeil.Money.payLeaf 32358400000000 2048 (Real.log q34)
                                                         let q286 := HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + HeckeWeil.Money.scale 0 (Real.log q35)
                                                         have q287 := HeckeWeil.Money.payRight _ _ _ q286 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q285)
                                                         have q288 := HeckeWeil.Money.payRight _ _ _ q231 _ (HeckeWeil.Money.payRight _ _ _ q282 _ q287)
                                                         have q289 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2048 _ _ q263 q3 (@HeckeWeil.Money.payLeft 2048 q268 q231 _ q3 q270))
                                                           (HeckeWeil.Money.payLeft _ _ _ q263 _ q288)
                                                         have q290 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr q34)
                                                         have q291 := HeckeWeil.Money.Translate.yes _ _ q290 (And.left (dim_bounds u))
                                                         have q292 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q291
                                                         have q293 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q277 q292)
                                                         have q294 := HeckeWeil.Money.payLe _ _ _ _ _ _ q284 q289 (HeckeWeil.Money.weakenEq _ _ q293)
                                                         have q295 := HeckeWeil.Money.payRight _ _ _ q146 _ (@HeckeWeil.Money.payRight 8192 _ _ q67 q72 (@HeckeWeil.Money.payRight 8192 _ _ q70 q72 (@HeckeWeil.Money.payLeaf 0 8192 q72)))
                                                         have q296 := HeckeWeil.Money.payLeft _ _ _ q262 _ (HeckeWeil.Money.payRight _ _ _ q250 _ q295)
                                                         let q297 := HeckeWeil.Money.scale 32358400002048 (Real.log q34)
                                                         let q298 := q297 + q46
                                                         let q299 := q282 + (q286 + q298)
                                                         let q300 := q231 + q299
                                                         have q301 := HeckeWeil.Money.payLeaf 0 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 1599 0))
                                                         have q302 := HeckeWeil.Money.payLeft _ _ _ q261 _ (HeckeWeil.Money.payLeft _ _ _ q78 _ q301)
                                                         let q303 := HeckeWeil.Money.scale 0 q72
                                                         have q304 := HeckeWeil.Money.payRight _ _ _ (q250 + (q146 + (q67 + (q70 + q303)))) _ (HeckeWeil.Money.payLeft _ _ _ q254 _ q302)
                                                         have q305 := HeckeWeil.Money.payRight _ _ _ q146 _ (@HeckeWeil.Money.payRight 8192 _ _ q67 q69 (@HeckeWeil.Money.payLeft 8192 q70 _ q303 q69 (@HeckeWeil.Money.payLeaf 8192 8192 q69)))
                                                         let q306 := q79 + q261 + q254
                                                         have q307 := HeckeWeil.Money.payLeft _ _ _ q306 _ (HeckeWeil.Money.payRight _ _ _ q250 _ q305)
                                                         have q308 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q300 _ q304) (HeckeWeil.Money.payRight _ _ _ q300 _ q307)
                                                         have q313 := fun (q309 : 0 < q76) => have q312 := (fun (q310 : q71 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.sqrtB _ q310) q309 :);
                                                           (HeckeWeil.Money.refuteLe _ _ q312 :)
                                                         have q314 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 99) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q6 q6
                                                           (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q6))) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass' _ _ q6)
                                                           (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q6 q6 (@HeckeWeil.Money.NormLemma.qp_mul 99 0 1 0 199 0 rfl) (@HeckeWeil.Money.NormLemma.rr q6)))
                                                         have q315 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 17) (HeckeWeil.Money.NormLemma.rr q34)
                                                         have q316 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q315 (HeckeWeil.Money.NormLemma.rr q2)
                                                         have q317 := HeckeWeil.Money.NormLemma.tr _ _ _ q316 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q34 q2) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q35
                                                           (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q34 q2)))
                                                         have q318 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q10 (@HeckeWeil.Money.NormLemma.co₂ _ q6 q6 _ _ (@HeckeWeil.Money.NormLemma.rr q6)
                                                           (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q6 _)) (HeckeWeil.Money.NormLemma.qp_nat 399)
                                                         have q319 := HeckeWeil.Money.NormLemma.tr _ _ _ q318 (HeckeWeil.Money.NormLemma.rpnat q10 399)
                                                         let q320 := q6 * 100
                                                         have q321 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q320 (Nat.cast (OfNat.ofNat (nat_lit 400)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 400) q319
                                                         have q322 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.ticomm q2 C) q321
                                                         have q323 := HeckeWeil.Money.NormLemma.tr _ _ _ q322 (HeckeWeil.Money.NormLemma.ticomm (C * q2) q15)
                                                         have q324 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q323)
                                                         have q325 := HeckeWeil.Money.NormLemma.tr _ _ _ q324 (HeckeWeil.Money.NormLemma.ti1' q27)
                                                         have q326 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) q325
                                                         have q327 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr C) q326
                                                         have q328 := HeckeWeil.Money.NormLemma.tr _ _ _ q327 (HeckeWeil.Money.NormLemma.ticomm C q27)
                                                         have q329 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 2) (HeckeWeil.Money.NormLemma.rr q38)
                                                         have q330 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 3 (Nat.cast k)) q329
                                                         have q331 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q328 q330
                                                         have q332 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q317 q331
                                                         have q333 := HeckeWeil.Money.NormLemma.tr _ _ _ q332 (@HeckeWeil.Money.NormLemma.tr _ _ q50 (@HeckeWeil.Money.NormLemma.tiass _ q35 q40) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q41
                                                           (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q35 q40)))
                                                         have q334 := HeckeWeil.Money.NormLemma.co Real.sqrt _ _ (HeckeWeil.Money.NormLemma.co Real.sqrt _ _ q333)
                                                         have q335 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q314 q334
                                                         have q336 := HeckeWeil.Money.NormLemma.tr _ _ _ q335 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q6 q56) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                           (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q6 q56)))
                                                         have q337 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q63) q336
                                                         have q338 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 199 0)
                                                         have q339 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q338 (@HeckeWeil.Money.NormLemma.tr _ _ q68 (@HeckeWeil.Money.NormLemma.tiass q56 q6 q63)
                                                           (@HeckeWeil.Money.NormLemma.co₂ _ q56 q56 _ q66 (@HeckeWeil.Money.NormLemma.rr q56) (@HeckeWeil.Money.NormLemma.ticomm q6 q63)))
                                                         have q340 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ q63) q339
                                                         have q341 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q63 _) q340
                                                         have q342 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 7) (HeckeWeil.Money.NormLemma.tr _ _ _ q337 q341)
                                                         have q343 := HeckeWeil.Money.NormLemma.tr _ _ _ q342 (@HeckeWeil.Money.NormLemma.tr _ _ q71 (@HeckeWeil.Money.NormLemma.tiass' _ _ q68) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q68 q68
                                                           (@HeckeWeil.Money.NormLemma.qp_mul 7 0 199 0 1599 0 rfl) (@HeckeWeil.Money.NormLemma.rr q68)))
                                                         have q344 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q320 _ q10 (@HeckeWeil.Money.NormLemma.co₂ _ q6 q6 _ _ (@HeckeWeil.Money.NormLemma.rr q6)
                                                           (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q6 _)) (HeckeWeil.Money.NormLemma.qp_nat 29)
                                                         have q345 := HeckeWeil.Money.NormLemma.tr _ _ _ q344 (HeckeWeil.Money.NormLemma.rpnat q10 29)
                                                         have q346 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q320 (Nat.cast (OfNat.ofNat (nat_lit 30)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 30) q345
                                                         have q347 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q346)
                                                         have q348 := HeckeWeil.Money.NormLemma.tr _ _ _ q347 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                         have q349 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (L u ^ 30 :)) q348
                                                         have q350 := HeckeWeil.Money.Translate.r_le (fractureV u k C (torRadiusV u C)) (torFluxV u) _ _ (HeckeWeil.Money.NormLemma.co Real.sqrt _ _ q343) q349
                                                         have q355 := HeckeWeil.Money.payLeft _ _ _ q254 _ (@HeckeWeil.Money.payLeft 16384 _ q79 q261 q77 (@HeckeWeil.Money.payRight 16384 _ q78 _ q77 (@HeckeWeil.Money.payLeaf 0 16384 q77)))
                                                         let q356 := q250 + (q146 + (q67 + (HeckeWeil.Money.scale 16384 q69 + q303)))
                                                         have q357 := HeckeWeil.Money.payRight _ _ _ q300 _ (HeckeWeil.Money.payRight _ _ _ q356 _ q355)
                                                         let q358 := HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 1599 0)) + HeckeWeil.Money.scale 0 q77
                                                         let q359 := q358 + q261 + q254
                                                         have q360 := HeckeWeil.Money.payScale 8192 2 (q300 + (q356 + q359)) (q300 + (q356 + q306)) q77 q357
                                                         have q361 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16384 q69) _ (HeckeWeil.Money.payLeaf 0 8192 q72)
                                                         have q362 := HeckeWeil.Money.payRight _ _ _ q146 _ (HeckeWeil.Money.payRight _ _ _ q67 _ q361)
                                                         have q363 := HeckeWeil.Money.payLeft _ _ _ q359 _ (HeckeWeil.Money.payRight _ _ _ q250 _ q362)
                                                         have q368 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192 q72) _ (HeckeWeil.Money.payLeaf 8192 8192 q69)
                                                         have q369 := HeckeWeil.Money.payRight _ _ _ q146 _ (HeckeWeil.Money.payRight _ _ _ q67 _ q368)
                                                         have q370 := HeckeWeil.Money.payLeft _ _ _ q359 _ (HeckeWeil.Money.payRight _ _ _ q250 _ q369)
                                                         have q371 := HeckeWeil.Money.payLeft _ _ _ q147 _ (@HeckeWeil.Money.payRight 8192 _ _ q183 q57 (@HeckeWeil.Money.payRight 8192 q241 q58 q249 q57
                                                           (@HeckeWeil.Money.payLeaf 0 8192 q57)))
                                                         have q372 := HeckeWeil.Money.payRight _ _ _ q300 _ (HeckeWeil.Money.payLeft _ _ _ q359 _ q371)
                                                         let q373 := q249 + q58
                                                         let q374 := q183 + q373
                                                         have q375 := HeckeWeil.Money.payRight _ _ _ q374 _ (@HeckeWeil.Money.payRight 8192 q73 _ q146 _ (@HeckeWeil.Money.payLeft 8192 q67 _ _ _ (@HeckeWeil.Money.payLeaf 8192 8192 _)))
                                                         have q376 := HeckeWeil.Money.payRight _ _ _ q300 _ (HeckeWeil.Money.payLeft _ _ _ q359 _ q375)
                                                         have q381 := fun (q377 : 0 < q71) => have q380 := (fun (q378 : q68 ≤ 0) => have q379 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1599 0 q68) q378 :);
                                                           (HeckeWeil.Money.absurdLe _ _ q379 q377 :) :); (HeckeWeil.Money.refuteLe _ _ q380 :)
                                                         have q385 := HeckeWeil.Money.payLeft _ _ _ q359 _ (@HeckeWeil.Money.payRight 8192 q147 _ q374 q64 (@HeckeWeil.Money.payLeft 8192 q146 _ q73 q64
                                                           (@HeckeWeil.Money.payRight 8192 _ q65 q145 q64 (HeckeWeil.Money.payLeaf 0 8192 q64))))
                                                         have q386 := HeckeWeil.Money.payLeft _ _ _ q225 _ (@HeckeWeil.Money.payRight 8192 q227 _ q230 q7 (@HeckeWeil.Money.payRight 8192 q8 _ _ q7 (@HeckeWeil.Money.payLeaf 331776 8192 q7)))
                                                         let q387 := q374 + (q145 + q65 + q73) + q359
                                                         have q388 := HeckeWeil.Money.payLeft _ _ _ q387 _ (HeckeWeil.Money.payLeft _ _ _ q299 _ q386)
                                                         have q389 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q300 _ q385) q388
                                                         have q395 := fun (q390 : 0 < q68) (q391 : 0 ≤ q56) => have q394 := (fun (q392 : q66 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q391 q392) q390 :);
                                                           (HeckeWeil.Money.refuteLe _ _ q394 :)
                                                         have q399 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 64716802726425 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 335872 4096 q7)
                                                         have q400 := HeckeWeil.Money.payLeft _ _ _ q225 _ (HeckeWeil.Money.payRight _ _ _ q230 _ q399)
                                                         have q401 := HeckeWeil.Money.payLeft _ _ _ q387 _ (HeckeWeil.Money.payLeft _ _ _ q299 _ q400)
                                                         have q402 := HeckeWeil.Money.payLeft _ _ _ q359 _ (@HeckeWeil.Money.payRight 8192 _ q74 q374 q62 (@HeckeWeil.Money.payLeft 8192 _ _ q73 q62
                                                           (@HeckeWeil.Money.payLeft 8192 q145 _ q65 q62 (HeckeWeil.Money.payLeaf 0 8192 q62))))
                                                         let q403 := q230 + (HeckeWeil.Money.scale 64716802726425 (Real.log 1) + HeckeWeil.Money.scale 335872 q7) + q225 + q299
                                                         let q404 := q374 + q74 + q359
                                                         have q405 := HeckeWeil.Money.payScale 4096 2 (q403 + q387) (q403 + q404) q62 (HeckeWeil.Money.payRight _ _ _ q403 _ q402)
                                                         have q411 := fun (q406 : 0 < q66) (q407 : 0 ≤ q63) => have q410 := (fun (q408 : q6 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q407 q408) q406 :);
                                                           (HeckeWeil.Money.refuteLe _ _ q410 :)
                                                         have q412 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q61) (Real.sqrt_nonneg q6)
                                                         let q415 := HeckeWeil.Money.scale 64716802726425 (Real.log 1) + HeckeWeil.Money.scale 8192 q7
                                                         let q416 := q230 + q415
                                                         have q417 := HeckeWeil.Money.payRight _ _ _ q416 _ (@HeckeWeil.Money.payLeft 327680 q114 _ q121 _ (@HeckeWeil.Money.payRight 327680 _ _ q113 _
                                                           (@HeckeWeil.Money.payLeaf 327680 327680 _)))
                                                         have q418 := HeckeWeil.Money.payLeft _ _ _ q404 _ (HeckeWeil.Money.payLeft _ _ _ q299 _ q417)
                                                         have q419 := HeckeWeil.Money.payLeft _ _ _ q225 _ (@HeckeWeil.Money.payRight 327680 q415 _ q230 q7 (@HeckeWeil.Money.payRight 327680 _ _ _ q7
                                                           (@HeckeWeil.Money.payLeaf 8192 327680 q7)))
                                                         have q420 := HeckeWeil.Money.payLeft _ _ _ q404 _ (HeckeWeil.Money.payLeft _ _ _ q299 _ q419)
                                                         have q421 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 491520 327680 q11)
                                                         have q422 := HeckeWeil.Money.payRight _ _ _ q416 _ (HeckeWeil.Money.payLeft _ _ _ q121 _ q421)
                                                         have q423 := HeckeWeil.Money.payLeft _ _ _ q404 _ (HeckeWeil.Money.payLeft _ _ _ q299 _ q422)
                                                         have q428 := HeckeWeil.Money.payLeft _ _ _ q74 _ (@HeckeWeil.Money.payLeft 2048 _ q183 q373 q51 (@HeckeWeil.Money.payLeft 2048 _ q52 _ q51 (@HeckeWeil.Money.payLeaf 0 2048 q51)))
                                                         let q429 := q416 + (q12 + q121)
                                                         let q430 := q429 + q299
                                                         have q431 := HeckeWeil.Money.payRight _ _ _ q430 _ (HeckeWeil.Money.payLeft _ _ _ q359 _ q428)
                                                         have q432 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q51) _ q177
                                                         have q433 := HeckeWeil.Money.payLeft _ _ _ q74 _ (HeckeWeil.Money.payLeft _ _ _ q373 _ q432)
                                                         have q434 := HeckeWeil.Money.payRight _ _ _ q430 _ (HeckeWeil.Money.payLeft _ _ _ q359 _ q433)
                                                         have q435 := HeckeWeil.Money.payRight _ _ _ q286 _ (@HeckeWeil.Money.payRight 2048 q46 _ q297 q42 (@HeckeWeil.Money.payLeft 2048 q43 _ q45 q42
                                                           (@HeckeWeil.Money.payLeaf 2048 2048 q42)))
                                                         have q436 := HeckeWeil.Money.payRight _ _ _ q429 _ (HeckeWeil.Money.payRight _ _ _ q282 _ q435)
                                                         let q437 := HeckeWeil.Money.scale 0 q51 + HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 17 0))
                                                         let q438 := q437 + q373 + q74 + q359
                                                         have q439 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q434 (HeckeWeil.Money.payLeft _ _ _ q438 _ q436)
                                                         have q444 := fun (q440 : 0 < q53) => have q443 := (fun (q441 : q50 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.sqrtB _ q441) q440 :);
                                                           (HeckeWeil.Money.refuteLe _ _ q443 :)
                                                         have q449 := fun (q445 : 0 < q56) => have q448 := (fun (q446 : q53 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.sqrtB _ q446) q445 :);
                                                           (HeckeWeil.Money.refuteLe _ _ q448 :)
                                                         have q455 := fun (q450 : 0 < q68) (q451 : 0 ≤ q66) => have q454 := (fun (q452 : q56 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q452 q451) q450 :);
                                                           (HeckeWeil.Money.refuteLe _ _ q454 :)
                                                         have q459 := HeckeWeil.Money.payRight _ _ _ q12 _ (@HeckeWeil.Money.payRight 2048 _ _ q103 q16 (@HeckeWeil.Money.payRight 2048 q17 q120 q108 q16
                                                           (@HeckeWeil.Money.payLeaf 2048 2048 q16)))
                                                         let q460 := HeckeWeil.Money.scale 2048 q22 + HeckeWeil.Money.scale 0 (Real.log C)
                                                         let q461 := q286 + (q297 + (HeckeWeil.Money.scale 4096 q42 + q45))
                                                         have q462 := HeckeWeil.Money.payLeft _ _ _ (q460 + q133 + q461) _ (HeckeWeil.Money.payRight _ _ _ q416 _ q459)
                                                         have q463 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q438 _ q462) (@HeckeWeil.Money.payLeft 2048 _ _ q438 q22 (@HeckeWeil.Money.payRight 2048 _ _ q429 q22
                                                           (@HeckeWeil.Money.payLeft 2048 _ q282 q461 q22 (HeckeWeil.Money.payLeft _ _ _ q133 _ q272))))
                                                         let q464 := q12 + q109
                                                         let q465 := q416 + q464
                                                         have q466 := HeckeWeil.Money.payRight _ _ _ q465 _ (@HeckeWeil.Money.payLeft 2048 _ _ q461 q25 (@HeckeWeil.Money.payRight 2048 q133 _ q460 q25 q126))
                                                         have q471 := HeckeWeil.Money.payLeft _ _ _ q58 _ (HeckeWeil.Money.payLeaf 4096 4096 q54)
                                                         have q472 := HeckeWeil.Money.payLeft _ _ _ q74 _ (HeckeWeil.Money.payRight _ _ _ q437 _ q471)
                                                         let q473 := q460 + (q26 + q125)
                                                         let q474 := q465 + (q473 + q461)
                                                         have q475 := HeckeWeil.Money.payRight _ _ _ q474 _ (HeckeWeil.Money.payLeft _ _ _ q359 _ q472)
                                                         have q476 := HeckeWeil.Money.payScale 2048 2 (q474 + (q437 + q59 + q74 + q359)) (q474 + q438) q54 q475
                                                         have q477 := HeckeWeil.Money.payLeft _ _ _ q74 _ (@HeckeWeil.Money.payLeft 2048 q437 _ q59 q51 (@HeckeWeil.Money.payLeft 2048 _ q52 _ q51 (@HeckeWeil.Money.payLeaf 0 2048 q51)))
                                                         have q478 := HeckeWeil.Money.payRight _ _ _ q474 _ (HeckeWeil.Money.payLeft _ _ _ q359 _ q477)
                                                         have q479 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q2)
                                                         have q480 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.relax _ _ hC) q479
                                                         have q481 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q10 200) q480
                                                         have q482 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q24) q481
                                                         have q483 := HeckeWeil.Money.DB.mulNN _ _ q482 (HeckeWeil.Money.relax _ _ hC)
                                                         have q484 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast k))
                                                         have q485 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (Nat.cast k)) q484
                                                         have q486 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 2 0 q38) q485
                                                         have q487 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q34)
                                                         have q488 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.addNN _ _ q483 q486) (HeckeWeil.Money.DB.mulNN _ _ q479 q487)
                                                         have q489 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 17 0 q41) q488
                                                         have q490 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.sqrtLog _ q489)
                                                         have q491 := HeckeWeil.Money.payRight _ _ _ q286 _ (@HeckeWeil.Money.payRight 2048 q46 _ q297 q44 (@HeckeWeil.Money.payRight 2048 q45 _ q43 q44
                                                           (@HeckeWeil.Money.payLeaf 2048 2048 q44)))
                                                         have q492 := HeckeWeil.Money.payRight _ _ _ q465 _ (HeckeWeil.Money.payRight _ _ _ q473 _ q491)
                                                         let q493 := q75 + q359
                                                         let q494 := HeckeWeil.Money.scale 4096 q44
                                                         let q495 := q297 + (q43 + q494)
                                                         have q496 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ (HeckeWeil.Money.payLeaf 0 2048 (Real.log q35))
                                                         have q497 := HeckeWeil.Money.payRight _ _ _ q473 _ (HeckeWeil.Money.payLeft _ _ _ q495 _ q496)
                                                         have q498 := HeckeWeil.Money.payLeft _ _ _ q493 _ (HeckeWeil.Money.payRight _ _ _ q465 _ q497)
                                                         have q499 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q493 _ q492) q498
                                                         have q504 := fun (q500 : 0 < q50) => have q503 := (fun (q501 : q41 ≤ 0) => have q502 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 17 0 q41) q501 :);
                                                           (HeckeWeil.Money.absurdLe _ _ q502 q500 :) :); (HeckeWeil.Money.refuteLe _ _ q503 :)
                                                         have q507 := HeckeWeil.Money.payRight _ _ _ q460 _ (@HeckeWeil.Money.payRight 2048 _ q125 q26 q31 (@HeckeWeil.Money.payRight 2048 _ q32 _ q31 (@HeckeWeil.Money.payLeaf 0 2048 q31)))
                                                         let q508 := q202 + q495
                                                         have q509 := HeckeWeil.Money.payRight _ _ _ q465 _ (HeckeWeil.Money.payLeft _ _ _ q508 _ q507)
                                                         have q510 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q31) _ (HeckeWeil.Money.payLeaf 0 2048 q28)
                                                         have q511 := HeckeWeil.Money.payRight _ _ _ q460 _ (HeckeWeil.Money.payRight _ _ _ q26 _ q510)
                                                         have q512 := HeckeWeil.Money.payRight _ _ _ q465 _ (HeckeWeil.Money.payLeft _ _ _ q508 _ q511)
                                                         have q513 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048 q22) _ (HeckeWeil.Money.payLeaf 0 2048 (Real.log C))
                                                         have q514 := HeckeWeil.Money.payLeft _ _ _ (q26 + (q29 + HeckeWeil.Money.scale 0 q31)) _ q513
                                                         have q515 := HeckeWeil.Money.payRight _ _ _ q465 _ (HeckeWeil.Money.payLeft _ _ _ q508 _ q514)
                                                         have q516 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q493 _ q512) (HeckeWeil.Money.payLeft _ _ _ q493 _ q515)
                                                         have q522 := HeckeWeil.Money.payLeft _ _ _ q254 _ (@HeckeWeil.Money.payRight 323584 _ q86 q358 _ (@HeckeWeil.Money.payLeft 323584 _ _ q85 _
                                                           (@HeckeWeil.Money.payLeaf 1755673 323584 _)))
                                                         let q523 := q23 + (q26 + (q29 + HeckeWeil.Money.scale 0 q31))
                                                         let q524 := q465 + (q523 + q508)
                                                         have q525 := HeckeWeil.Money.payRight _ _ _ q524 _ (HeckeWeil.Money.payRight _ _ _ q75 _ q522)
                                                         have q526 := HeckeWeil.Money.payRight _ _ _ q524 _ (@HeckeWeil.Money.payRight 323584 _ q359 q75 q84 (@HeckeWeil.Money.payLeft 323584 _ _ q254 q84
                                                           (@HeckeWeil.Money.payRight 323584 q86 q261 q358 q84 q258)))
                                                         have q527 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 323584 q84) _ (HeckeWeil.Money.payLeaf 323584 323584 q82)
                                                         have q528 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1755673 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q527
                                                         have q529 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payRight _ _ _ q358 _ q528)
                                                         have q530 := HeckeWeil.Money.payRight _ _ _ q524 _ (HeckeWeil.Money.payRight _ _ _ q75 _ q529)
                                                         let q532 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q80)
                                                         let q534 := q10 ^ HeckeWeil.Money.NormLemma.qp 8 9
                                                         let q539 := HeckeWeil.Money.scale 1 q534
                                                         let q540 := HeckeWeil.Money.scale 1 q6 + q539
                                                         have q541 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q81) _ (HeckeWeil.Money.payLeaf 0 1 q532)
                                                         have q542 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q541
                                                         have q543 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q532) _ (HeckeWeil.Money.payLeaf 1 1 q81)
                                                         have q544 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q543
                                                         have q546 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6) _ (HeckeWeil.Money.payLeaf 0 1 q534)
                                                         have q547 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q3 + (HeckeWeil.Money.scale 2 q81 + HeckeWeil.Money.scale 0 q532)) _ q546
                                                         have q548 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q81 + HeckeWeil.Money.scale 0 q532) _ (HeckeWeil.Money.payLeaf 1 1 q3)
                                                         have q549 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6 + HeckeWeil.Money.scale 0 q534) _ q548
                                                         have q557 := fun (q531 : q532 = q81) (q533 : q534 ≤ q3) (q535 : q3 ≤ q6) (q536 : 0 < q534) (q537 : q6 ≤ q532) => have q545 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (HeckeWeil.Money.payRight _ _ _ q540 _ q542) (HeckeWeil.Money.payRight _ _ _ q540 _ q544) (HeckeWeil.Money.weakenEq _ _ q531) :);
                                                           have q550 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q549 (@HeckeWeil.Money.payLeft 1 _ _ _ q6 (@HeckeWeil.Money.payLeft 1 _ _ _ q6 (@HeckeWeil.Money.payLeaf 1 1 q6))) q535 :);
                                                           have q551 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q547 q549 q533) q550 :); have q552 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (@HeckeWeil.Money.payLeft 1 q540 _ _ q6 (@HeckeWeil.Money.payLeft 1 _ _ q539 q6 (@HeckeWeil.Money.payLeaf 1 1 q6))) (HeckeWeil.Money.payRight _ _ _ q540 _ q542) q537 :);
                                                           have q556 := (fun (q538 : q81 ≤ 0) => have q553 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q81 _ (@HeckeWeil.Money.payRight 1 _ _ _ q81 q544)
                                                           (@HeckeWeil.Money.payZero 1 _) q538) q552 :); have q554 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q534 (@HeckeWeil.Money.payZero 1 _)
                                                           (@HeckeWeil.Money.payLeft 1 _ _ _ q534 (@HeckeWeil.Money.payRight 1 _ q539 _ q534 (HeckeWeil.Money.payLeaf 0 1 q534))) q536) q553 :); have q555 := (HeckeWeil.Money.stepLT _ _ _
                                                           (HeckeWeil.Money.stepLL _ _ _ q545 q551) q554 :); (HeckeWeil.Money.crash _ q555 :) :); (HeckeWeil.Money.refuteLe _ _ q556 :)
                                                         have q558 := HeckeWeil.Money.NormLemma.ticomm q80 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q559 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                         have q560 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                         have q561 := HeckeWeil.Money.Translate.rdiv (Nat.cast 9) ((10 ^ 1 : ℝ) :)
                                                         have q562 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                                                         have q563 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                                                         have q564 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                                                         have q565 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q563 q564
                                                         have q566 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q562 q565)
                                                         have q567 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q566) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                                                         have q568 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 8) q567
                                                         have q569 := HeckeWeil.Money.NormLemma.tr _ _ _ q568 (HeckeWeil.Money.NormLemma.qp_mul 8 0 0 9 8 9 rfl)
                                                         have q570 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 9 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q561 q569)
                                                         have q571 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q320 _ q10 (@HeckeWeil.Money.NormLemma.co₂ _ q6 q6 _ _ (@HeckeWeil.Money.NormLemma.rr q6)
                                                           (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q6 _)) q570
                                                         have q572 := HeckeWeil.Money.Translate.r_le (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.9) _ _ _ q571 (HeckeWeil.Money.NormLemma.rr q3)
                                                         have q573 := HeckeWeil.Money.Translate.yes _ _ q572 (@And.left _ _ (@R_bounds u))
                                                         have q574 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                         have q575 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q574
                                                         have q576 := HeckeWeil.Money.Translate.yes _ _ q575 (And.left (@And.right _ _ (@R_bounds u)))
                                                         have q578 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                           (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q80 q80 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q80)))
                                                         have q579 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q574 q578) (Param.r_eq u.base)
                                                         have q580 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ q277 q576) (HeckeWeil.Money.weakenEq _ _ q579)
                                                         have q584 := HeckeWeil.Money.payLeaf 4096 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
                                                         have q585 := HeckeWeil.Money.payLeft _ _ _ q495 _ (HeckeWeil.Money.payLeft _ _ _ q36 _ q584)
                                                         have q586 := HeckeWeil.Money.payRight _ _ _ q465 _ (HeckeWeil.Money.payRight _ _ _ q523 _ q585)
                                                         let q587 := HeckeWeil.Money.scale 647168 q82 + HeckeWeil.Money.scale 323584 q84
                                                         let q588 := q358 + (HeckeWeil.Money.scale 1755673 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q587)
                                                         let q589 := q75 + (q588 + q254)
                                                         let q590 := q523 + (q37 + q495)
                                                         let q591 := q465 + q590 + q589
                                                         have q592 := HeckeWeil.Money.payScale 1 4096 q591 (q524 + q589) (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) (HeckeWeil.Money.payLeft _ _ _ q589 _ q586)
                                                         have q593 := HeckeWeil.Money.payLeft _ _ _ q464 _ (@HeckeWeil.Money.payLeft 6493 q230 _ q415 _ (@HeckeWeil.Money.payRight 6493 _ _ q4 _ (@HeckeWeil.Money.payLeaf 1534838 6493 _)))
                                                         have q594 := HeckeWeil.Money.payLeft _ _ _ q589 _ (HeckeWeil.Money.payLeft _ _ _ q590 _ q593)
                                                         let q595 := q4 + HeckeWeil.Money.scale 1541331 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q415 + q464 + q590 + q589
                                                         have q596 := HeckeWeil.Money.payScale 1 6493 q591 q595 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q594
                                                         have q597 := HeckeWeil.Money.LogConst.powBound 2 1 4096 6493 rfl
                                                         have q599 := HeckeWeil.Money.payLeaf 57693 1483638 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q600 := HeckeWeil.Money.payLeft _ _ _ q415 _ (HeckeWeil.Money.payRight _ _ _ q4 _ q599)
                                                         have q601 := HeckeWeil.Money.payLeft _ _ _ q590 _ (HeckeWeil.Money.payLeft _ _ _ q464 _ q600)
                                                         let q602 := q4 + HeckeWeil.Money.scale 57693 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         let q603 := q602 + q415
                                                         let q604 := q603 + q464 + q590
                                                         let q605 := q604 + q589
                                                         have q606 := HeckeWeil.Money.payScale 78 19021 q605 q595 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q589 _ q601)
                                                         have q607 := HeckeWeil.Money.payLeaf 8192 319488 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q608 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 2048 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q253 _ q607)
                                                         have q609 := HeckeWeil.Money.payRight _ _ _ q75 _ (HeckeWeil.Money.payRight _ _ _ q588 _ q608)
                                                         let q610 := q253 + HeckeWeil.Money.scale 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 8192 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 2048 (Real.log (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 327680 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                         let q611 := q75 + (q588 + q610)
                                                         have q612 := HeckeWeil.Money.payScale 78 4096 q605 (q604 + q611) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q604 _ q609)
                                                         have q613 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                         have q614 := HeckeWeil.Money.payLeft _ _ _ q611 _ (@HeckeWeil.Money.payLeft 16384 _ _ q590 q14 (@HeckeWeil.Money.payRight 16384 _ q464 q603 q14
                                                           (@HeckeWeil.Money.payRight 16384 _ q109 q12 q14 q104)))
                                                         have q615 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 1599 0))) _ (HeckeWeil.Money.payLeaf 0 16384 q77)
                                                         have q616 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1755673 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q587) _ q615
                                                         have q617 := HeckeWeil.Money.payRight _ _ _ q75 _ (HeckeWeil.Money.payLeft _ _ _ q610 _ q616)
                                                         let q618 := q12 + (q103 + q18)
                                                         let q619 := q603 + q618 + q590
                                                         have q621 := HeckeWeil.Money.payLeaf 0 1755673 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                         have q622 := HeckeWeil.Money.payRight _ _ _ q79 _ (HeckeWeil.Money.payLeft _ _ _ q587 _ q621)
                                                         have q623 := HeckeWeil.Money.payRight _ _ _ q75 _ (HeckeWeil.Money.payLeft _ _ _ q610 _ q622)
                                                         have q624 := HeckeWeil.Money.payLeft _ _ _ q618 _ (@HeckeWeil.Money.payRight 1755673 q415 _ q602 _ (@HeckeWeil.Money.payLeft 1755673 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 64716802726425 1755673 _)))
                                                         have q625 := HeckeWeil.Money.payLeft _ _ _ (q75 + (q79 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q587) + q610)) _
                                                           (HeckeWeil.Money.payLeft _ _ _ q590 _ q624)
                                                         have q626 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q632 := fun (q627 : 0 < q81) (q628 : 0 ≤ q80) => have q631 := (fun (q629 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                                           (HeckeWeil.Money.DB.mulBN _ _ q629 q628) q627 :); (HeckeWeil.Money.refuteLe _ _ q631 :)
                                                         have q641 := fun (q633 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q634 : HeckeWeil.Money.scale 10000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q636 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _
                                                           (@HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q633 :); have q637 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _
                                                           (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q634 :); have q640 := (fun (q635 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q638 := (HeckeWeil.Money.stepTL _ _ _ q637
                                                           (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q635) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q636 q638) :) :); (HeckeWeil.Money.refuteLe _ _ q640 :)
                                                         have q642 := HeckeWeil.Money.protectCut _ q641 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                         have q646 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q527
                                                         have q647 := HeckeWeil.Money.payLeft _ _ _ q610 _ (HeckeWeil.Money.payRight _ _ _ q79 _ q646)
                                                         have q648 := HeckeWeil.Money.payRight _ _ _ (q602 + (HeckeWeil.Money.scale 64716804482098 (Real.log 1) + HeckeWeil.Money.scale 8192 q7) + q618 + q590) _
                                                           (HeckeWeil.Money.payRight _ _ _ q75 _ q647)
                                                         have q649 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 64716804482098 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 8192 323584 q7)
                                                         have q650 := HeckeWeil.Money.payLeft _ _ _ q618 _ (HeckeWeil.Money.payRight _ _ _ q602 _ q649)
                                                         let q651 := q75 + (q79 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q85) + q610)
                                                         have q652 := HeckeWeil.Money.payLeft _ _ _ q651 _ (HeckeWeil.Money.payLeft _ _ _ q590 _ q650)
                                                         have q656 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q532) _ (HeckeWeil.Money.payLeaf 0 1 q81)
                                                         have q657 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6) _ q656
                                                         have q658 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q81) _ (HeckeWeil.Money.payLeaf 1 1 q532)
                                                         have q659 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6) _ q658
                                                         have q664 := fun (q653 : q532 = q81) (q654 : q532 ≤ q6) => have q660 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q657 q659 (HeckeWeil.Money.flipEq _ _ q653) :); have q663 := (fun
                                                           (q655 : q6 < q81) => have q661 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q532 q6 q659 (@HeckeWeil.Money.payLeft 1 _ _ _ q6
                                                           (@HeckeWeil.Money.payLeaf 1 1 q6)) q654) (@HeckeWeil.Money.payLt 0 _ _ _ q6 q81 (@HeckeWeil.Money.payLeft 1 _ _ _ q6 (@HeckeWeil.Money.payLeaf 1 1 q6)) q657 q655) :);
                                                           (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q660 q661) :) :); (HeckeWeil.Money.refuteLt _ _ q663 :)
                                                         have q665 := HeckeWeil.Money.DB.rpPos _ q80 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                         have q666 := HeckeWeil.Money.DB.logPosLe _ _ q665 (HeckeWeil.Money.flipEq _ _ q579)
                                                         have q667 := HeckeWeil.Money.protectCut _ q664 (HeckeWeil.Money.DB.rpLog _ _ _ q558 q559) q666
                                                         have q669 := HeckeWeil.Money.payLeaf 64716802402841 2079257 (Real.log 1)
                                                         have q670 := HeckeWeil.Money.payRight _ _ _ q602 _ (HeckeWeil.Money.payLeft _ _ _ q8 _ q669)
                                                         have q671 := HeckeWeil.Money.payLeft _ _ _ q590 _ (HeckeWeil.Money.payLeft _ _ _ q618 _ q670)
                                                         have q672 := HeckeWeil.Money.payLeaf 57693 2079257 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         let q673 := HeckeWeil.Money.scale 64716802402841 (Real.log 1) + q8
                                                         have q674 := HeckeWeil.Money.payLeft _ _ _ q673 _ (HeckeWeil.Money.payRight _ _ _ q4 _ q672)
                                                         have q675 := HeckeWeil.Money.payLeft _ _ _ q590 _ (HeckeWeil.Money.payLeft _ _ _ q618 _ q674)
                                                         let q676 := q4 + HeckeWeil.Money.scale 2136950 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q673 + q618
                                                         let q677 := q676 + q590
                                                         have q678 := HeckeWeil.Money.payScale 2079257 1 (q602 + q673 + q618 + q590 + q651) (q677 + q651) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           (HeckeWeil.Money.payLeft _ _ _ q651 _ q675)
                                                         have q679 := HeckeWeil.Money.payLeft _ _ _ q610 _ (@HeckeWeil.Money.payRight 2079257 _ q86 q79 _ (@HeckeWeil.Money.payLeft 2079257 _ _ q85 _ (@HeckeWeil.Money.payLeaf 0 2079257 _)))
                                                         have q680 := HeckeWeil.Money.payRight _ _ _ q677 _ (HeckeWeil.Money.payRight _ _ _ q75 _ q679)
                                                         have q686 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
                                                         have q690 := fun (q681 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q682 : HeckeWeil.Money.scale 10000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q684 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _
                                                           (@HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q681 :); have q685 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _
                                                           (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 0 13385692 _))) q682 :); have q689 := (fun (q683 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
                                                           have q687 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q686 q683 :); have q688 := (HeckeWeil.Money.stepTT _ _ _ q684 (HeckeWeil.Money.stepTL _ _ _ q685 q687) :);
                                                           (HeckeWeil.Money.crash _ q688 :) :); (HeckeWeil.Money.refuteLe _ _ q689 :)
                                                         have q691 := HeckeWeil.Money.protectCut _ q690 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                         have q692 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                           (HeckeWeil.Money.Bridge.dyadic _ _ _ q626 1) HeckeWeil.Money.DB.onePos q691
                                                         have q693 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q651 _ q671) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q678 q680) q692
                                                         have q695 := HeckeWeil.Money.payRight _ _ _ q37 _ (@HeckeWeil.Money.payRight 2048 q46 _ q297 q44 (@HeckeWeil.Money.payRight 2048 q45 q494 q43 q44
                                                           (@HeckeWeil.Money.payLeaf 2048 2048 q44)))
                                                         have q696 := HeckeWeil.Money.payRight _ _ _ q676 _ (HeckeWeil.Money.payRight _ _ _ q523 _ q695)
                                                         let q697 := q75 + (q87 + q610)
                                                         have q698 := HeckeWeil.Money.payLeft _ _ _ q618 _ (@HeckeWeil.Money.payLeft 2048 _ q5 q673 _ (@HeckeWeil.Money.payRight 2048 _ _ q4 _ (@HeckeWeil.Money.payLeaf 2136950 2048 _)))
                                                         let q699 := q37 + q298
                                                         let q700 := q523 + q699
                                                         have q701 := HeckeWeil.Money.payLeft _ _ _ q697 _ (HeckeWeil.Money.payLeft _ _ _ q700 _ q698)
                                                         let q702 := q5 + q673 + q618
                                                         have q703 := HeckeWeil.Money.payScale 2048 1 (q676 + q700 + q697) (q702 + q700 + q697) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q701
                                                         have q704 := HeckeWeil.Money.payRight _ _ _ q23 _ (@HeckeWeil.Money.payRight 2048 _ _ q26 q31 (@HeckeWeil.Money.payRight 2048 _ q32 q29 q31 (@HeckeWeil.Money.payLeaf 0 2048 q31)))
                                                         have q705 := HeckeWeil.Money.payRight _ _ _ q702 _ (HeckeWeil.Money.payLeft _ _ _ q699 _ q704)
                                                         have q706 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q703 (HeckeWeil.Money.payLeft _ _ _ q697 _ q705)
                                                         have q712 := fun (q707 : 0 < q41) (q708 : 0 ≤ q35) => have q711 := (fun (q709 : q40 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q709 q708) q707 :);
                                                           (HeckeWeil.Money.refuteLe _ _ q711 :)
                                                         let q716 := HeckeWeil.Money.scale 2 q39
                                                         let q718 := HeckeWeil.Money.scale 2 q30
                                                         let q719 := HeckeWeil.Money.scale 0 q40
                                                         have q720 := HeckeWeil.Money.payLeft _ _ _ (q716 + q719) _ (HeckeWeil.Money.payLeaf 2 2 q30)
                                                         let q721 := HeckeWeil.Money.scale 4 q30
                                                         have q722 := HeckeWeil.Money.payRight _ _ _ q721 _ (@HeckeWeil.Money.payLeft 2 q716 _ q719 q39 (@HeckeWeil.Money.payLeaf 2 2 q39))
                                                         have q728 := fun (q714 : q40 = q40) (q715 : q716 < q40) => have q723 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ q718 q40
                                                           (@HeckeWeil.Money.payRight 2 _ _ q716 q40 (@HeckeWeil.Money.payLeaf 0 2 q40))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q720 q722) (HeckeWeil.Money.weakenEq _ _ q714) :);
                                                           have q724 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q39 q722) (@HeckeWeil.Money.payRight 1 _ _ q721 q40 (@HeckeWeil.Money.payRight 1 q719 _ q716 q40
                                                           (@HeckeWeil.Money.payLeaf 0 1 q40))) q715 :); have q727 := (fun (q717 : q718 ≤ q40) => have q725 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q30
                                                           (@HeckeWeil.Money.payLeft 2 q718 q721 _ q30 (HeckeWeil.Money.payLeaf 2 2 q30))) (@HeckeWeil.Money.payRight 1 _ _ q718 q40 (@HeckeWeil.Money.payRight 1 _ _ q716 q40
                                                           (@HeckeWeil.Money.payLeaf 1 1 q40))) q717 :); have q726 := (HeckeWeil.Money.stepLT _ _ _ q723 (HeckeWeil.Money.stepTL _ _ _ q724 q725) :); (HeckeWeil.Money.crash _ q726 :) :);
                                                           (HeckeWeil.Money.refuteLe _ _ q727 :)
                                                         let q730 := Real.log q39
                                                         let q731 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q730
                                                         have q736 := fun (q729 : q731 < q44) (q732 : 0 < q40) => have q735 := (fun (q733 : q40 ≤ q716) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q40 q44
                                                           (HeckeWeil.Money.Bridge.right q40) _ q716 q731 (@HeckeWeil.Money.Bridge.dyadic _ q39 q730 (@HeckeWeil.Money.Bridge.right q39) 1) q732 q733) q729 :);
                                                           (HeckeWeil.Money.refuteLe _ _ q735 :)
                                                         let q739 := q10 ^ 5000
                                                         let q740 := q739 * q2
                                                         let q741 := Real.log q740
                                                         let q742 := Real.log (Nat.cast k)
                                                         let q746 := Real.log q3
                                                         let q748 := Real.log q38
                                                         let q751 := Real.log q739
                                                         let q754 := Real.log q534
                                                         let q768 := HeckeWeil.Money.scale 4096 q3
                                                         let q769 := q768 + (HeckeWeil.Money.scale 1251798000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1440199315 (Real.log 1))
                                                         let q770 := HeckeWeil.Money.scale 188416000 q7
                                                         let q771 := HeckeWeil.Money.scale 190054400 q11 + HeckeWeil.Money.scale 188416000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                         let q772 := q769 + (q770 + q771)
                                                         let q773 := HeckeWeil.Money.scale 4096 q25
                                                         let q774 := HeckeWeil.Money.scale 4096 q28
                                                         let q775 := HeckeWeil.Money.scale 4096 q31
                                                         let q776 := q773 + (q774 + q775)
                                                         let q777 := q281 + HeckeWeil.Money.scale 4096 (Real.log C)
                                                         have q778 := HeckeWeil.Money.payLeft _ _ _ q777 _ (HeckeWeil.Money.payLeaf 0 4096 q16)
                                                         have q779 := HeckeWeil.Money.payRight _ _ _ q772 _ (HeckeWeil.Money.payLeft _ _ _ q776 _ q778)
                                                         let q780 := HeckeWeil.Money.scale 4096 q748
                                                         let q781 := HeckeWeil.Money.scale 4096 q730
                                                         let q782 := q780 + (HeckeWeil.Money.scale 4096 q742 + q781)
                                                         let q783 := q494 + HeckeWeil.Money.scale 1251783315 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                         let q784 := HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + q783
                                                         let q785 := q782 + q784
                                                         let q786 := HeckeWeil.Money.scale 188416000 q754
                                                         let q787 := HeckeWeil.Money.scale 4096 q751
                                                         let q788 := HeckeWeil.Money.scale 188416000 q746 + q787
                                                         let q789 := HeckeWeil.Money.scale 4096 q741
                                                         let q790 := q789 + (HeckeWeil.Money.scale 188416000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 188416000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                         let q791 := q786 + q788 + q790
                                                         let q792 := q785 + q791
                                                         have q793 := HeckeWeil.Money.payRight _ _ _ q769 _ (@HeckeWeil.Money.payRight 1638400 q771 _ q770 q11 (@HeckeWeil.Money.payLeft 1638400 _ _ _ q11
                                                           (@HeckeWeil.Money.payLeaf 190054400 1638400 q11)))
                                                         let q794 := HeckeWeil.Money.scale 0 q16
                                                         let q795 := q794 + q777
                                                         let q796 := q795 + q776
                                                         have q797 := HeckeWeil.Money.payLeft _ _ _ q792 _ (HeckeWeil.Money.payLeft _ _ _ q796 _ q793)
                                                         let q798 := q769 + (q770 + (HeckeWeil.Money.scale 191692800 q11 + HeckeWeil.Money.scale 188416000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))
                                                         have q799 := HeckeWeil.Money.payScale 4096 400 (q772 + q796 + q792) (q798 + q796 + q792) q11 q797
                                                         have q801 := HeckeWeil.Money.payRight _ _ _ q798 _ (@HeckeWeil.Money.payRight 4096 q776 _ q795 q25 (@HeckeWeil.Money.payLeft 4096 q773 _ _ q25
                                                           (@HeckeWeil.Money.payLeaf 4096 4096 q25)))
                                                         have q802 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q792 _ q801)
                                                         have q803 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192 q25) _ (@HeckeWeil.Money.payLeft 4096 q774 _ q775 q28 (@HeckeWeil.Money.payLeaf 4096 4096 q28))
                                                         have q804 := HeckeWeil.Money.payRight _ _ _ q798 _ (HeckeWeil.Money.payRight _ _ _ q795 _ q803)
                                                         have q806 := HeckeWeil.Money.payLeft _ _ _ q791 _ (@HeckeWeil.Money.payLeft 4096 _ q782 q784 q748 (@HeckeWeil.Money.payLeft 4096 _ q780 _ q748 (@HeckeWeil.Money.payLeaf 0 4096 q748)))
                                                         let q807 := HeckeWeil.Money.scale 8192 q28 + q775
                                                         let q808 := HeckeWeil.Money.scale 8192 q25 + q807
                                                         let q809 := q795 + q808
                                                         let q810 := q798 + q809
                                                         have q811 := HeckeWeil.Money.payLeft _ _ _ q781 _ (HeckeWeil.Money.payLeaf 0 4096 q742)
                                                         have q812 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q748) _ q811
                                                         have q813 := HeckeWeil.Money.payLeft _ _ _ q791 _ (HeckeWeil.Money.payLeft _ _ _ q784 _ q812)
                                                         have q814 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q810 _ q813)
                                                         have q816 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 188416000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 171212800 20480000 q11)
                                                         have q817 := HeckeWeil.Money.payRight _ _ _ q769 _ (HeckeWeil.Money.payRight _ _ _ q770 _ q816)
                                                         let q818 := HeckeWeil.Money.scale 0 q748 + (HeckeWeil.Money.scale 0 q742 + q781) + q784
                                                         let q819 := q818 + q791
                                                         have q820 := HeckeWeil.Money.payLeft _ _ _ q819 _ (HeckeWeil.Money.payLeft _ _ _ q809 _ q817)
                                                         let q821 := HeckeWeil.Money.scale 171212800 q11
                                                         let q822 := q770 + (q821 + HeckeWeil.Money.scale 188416000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
                                                         let q823 := q769 + q822 + q809
                                                         have q824 := HeckeWeil.Money.payScale 4096 5000 (q823 + q819) (q810 + q819) q11 q820
                                                         have q825 := HeckeWeil.Money.payLeft _ _ _ q790 _ (@HeckeWeil.Money.payRight 4096 q788 _ q786 q751 (@HeckeWeil.Money.payRight 4096 q787 _ _ q751
                                                           (@HeckeWeil.Money.payLeaf 4096 4096 q751)))
                                                         have q826 := HeckeWeil.Money.payRight _ _ _ q823 _ (HeckeWeil.Money.payRight _ _ _ q818 _ q825)
                                                         have q828 := HeckeWeil.Money.payLeaf 1440199315 188416000 (Real.log 1)
                                                         have q829 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1251798000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q828
                                                         have q830 := HeckeWeil.Money.payLeft _ _ _ q822 _ (HeckeWeil.Money.payRight _ _ _ q768 _ q829)
                                                         let q831 := HeckeWeil.Money.scale 188416000 q746 + HeckeWeil.Money.scale 8192 q751
                                                         let q832 := q786 + q831
                                                         have q833 := HeckeWeil.Money.payLeft _ _ _ (q818 + (q832 + q790)) _ (HeckeWeil.Money.payLeft _ _ _ q809 _ q830)
                                                         have q837 := HeckeWeil.Money.payLeaf 0 188416000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q838 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q837
                                                         have q839 := HeckeWeil.Money.payRight _ _ _ q832 _ (HeckeWeil.Money.payRight _ _ _ q789 _ q838)
                                                         let q840 := q768 + (HeckeWeil.Money.scale 1251798000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1628615315 (Real.log 1))
                                                         let q841 := q840 + q822 + q809
                                                         have q842 := HeckeWeil.Money.payRight _ _ _ q841 _ (HeckeWeil.Money.payRight _ _ _ q818 _ q839)
                                                         let q843 := q818 + (q832 + (q789 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q844 := HeckeWeil.Money.payScale 188416000 1 (q841 + q843) (q841 + (q818 + (q832 + (q789 + (HeckeWeil.Money.scale 188416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q842
                                                         have q845 := HeckeWeil.Money.payLeaf 0 188416000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                         have q846 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 188416000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q845
                                                         have q847 := HeckeWeil.Money.payRight _ _ _ q832 _ (HeckeWeil.Money.payRight _ _ _ q789 _ q846)
                                                         have q848 := HeckeWeil.Money.payRight _ _ _ q841 _ (HeckeWeil.Money.payRight _ _ _ q818 _ q847)
                                                         have q849 := HeckeWeil.Money.payLeaf 188416000 188416000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                         have q850 := HeckeWeil.Money.payRight _ _ _ q770 _ (HeckeWeil.Money.payRight _ _ _ q821 _ q849)
                                                         have q851 := HeckeWeil.Money.payLeft _ _ _ q809 _ (HeckeWeil.Money.payRight _ _ _ q840 _ q850)
                                                         let q853 := q770 + (q821 + HeckeWeil.Money.scale 376832000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
                                                         have q854 := HeckeWeil.Money.payLeaf 874966000 376832000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q855 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1440199315 (Real.log 1)) _ q854
                                                         have q856 := HeckeWeil.Money.payLeft _ _ _ q853 _ (HeckeWeil.Money.payRight _ _ _ q768 _ q855)
                                                         have q857 := HeckeWeil.Money.payLeft _ _ _ q843 _ (HeckeWeil.Money.payLeft _ _ _ q809 _ q856)
                                                         let q858 := q768 + (HeckeWeil.Money.scale 874966000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1440199315 (Real.log 1))
                                                         let q859 := q858 + q853
                                                         let q860 := q859 + q809
                                                         have q861 := HeckeWeil.Money.payScale 188416000 2 (q860 + q843) (q769 + q853 + q809 + q843) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q857
                                                         have q862 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q861 (@HeckeWeil.Money.payLeft 188416000 _ _ q843 _ (@HeckeWeil.Money.payLeft 188416000 _ _ q809 _
                                                           (@HeckeWeil.Money.payLeft 188416000 q769 q840 q853 _ (HeckeWeil.Money.payRight _ _ _ q768 _ q829))))
                                                         have q863 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q845
                                                         have q864 := HeckeWeil.Money.payRight _ _ _ q832 _ (HeckeWeil.Money.payRight _ _ _ q789 _ q863)
                                                         have q865 := HeckeWeil.Money.payRight _ _ _ q860 _ (HeckeWeil.Money.payRight _ _ _ q818 _ q864)
                                                         have q867 := HeckeWeil.Money.payLeft _ _ _ q808 _ (@HeckeWeil.Money.payRight 4096 _ q777 q794 q22 (@HeckeWeil.Money.payLeft 4096 _ q281 _ q22 (@HeckeWeil.Money.payLeaf 0 4096 q22)))
                                                         let q868 := q789 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 188416000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                         let q869 := q818 + (q832 + q868)
                                                         have q870 := HeckeWeil.Money.payLeft _ _ _ q869 _ (HeckeWeil.Money.payRight _ _ _ q859 _ q867)
                                                         have q871 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q22) _ (HeckeWeil.Money.payLeaf 4096 4096 (Real.log C))
                                                         have q872 := HeckeWeil.Money.payLeft _ _ _ q808 _ (HeckeWeil.Money.payRight _ _ _ q794 _ q871)
                                                         have q873 := HeckeWeil.Money.payLeft _ _ _ q869 _ (HeckeWeil.Money.payRight _ _ _ q859 _ q872)
                                                         let q874 := q794 + (HeckeWeil.Money.scale 0 q22 + HeckeWeil.Money.scale 8192 (Real.log C)) + q808
                                                         have q875 := HeckeWeil.Money.payLeft _ _ _ q874 _ (@HeckeWeil.Money.payLeft 4096 q858 _ q853 q3 (@HeckeWeil.Money.payLeft 4096 q768 _ _ q3 (@HeckeWeil.Money.payLeaf 4096 4096 q3)))
                                                         have q876 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q873 (HeckeWeil.Money.payLeft _ _ _ q869 _ q875)
                                                         let q879 := HeckeWeil.Money.scale 8192 q3 + (HeckeWeil.Money.scale 874966000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1440199315 (Real.log 1))
                                                         have q880 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q7) _ (HeckeWeil.Money.payRight _ _ _ q821 _ q849)
                                                         have q881 := HeckeWeil.Money.payLeft _ _ _ q874 _ (HeckeWeil.Money.payRight _ _ _ q879 _ q880)
                                                         have q882 := HeckeWeil.Money.payLeft _ _ _ q874 _ (@HeckeWeil.Money.payRight 188416000 _ q853 q879 q7 (@HeckeWeil.Money.payLeft 188416000 _ q770 _ q7
                                                           (@HeckeWeil.Money.payLeaf 0 188416000 q7)))
                                                         have q883 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q869 _ q881) (HeckeWeil.Money.payLeft _ _ _ q869 _ q882)
                                                         have q884 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 188416000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 171212800 188416000 q11)
                                                         have q885 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q7) _ q884
                                                         have q886 := HeckeWeil.Money.payLeft _ _ _ q874 _ (HeckeWeil.Money.payRight _ _ _ q879 _ q885)
                                                         have q888 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 188416000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 190054400 169574400 q11)
                                                         have q889 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q7) _ q888
                                                         have q890 := HeckeWeil.Money.payLeft _ _ _ q874 _ (HeckeWeil.Money.payRight _ _ _ q879 _ q889)
                                                         let q891 := HeckeWeil.Money.scale 0 q7 + q771
                                                         let q892 := q879 + q891
                                                         let q893 := q892 + q874
                                                         let q894 := q893 + q869
                                                         have q895 := HeckeWeil.Money.payScale 18841600 9 q894 (q879 + (HeckeWeil.Money.scale 0 q7 + (HeckeWeil.Money.scale 359628800 q11 + HeckeWeil.Money.scale 188416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0)))) + q874 + q869) q11 (HeckeWeil.Money.payLeft _ _ _ q869 _ q890)
                                                         have q896 := HeckeWeil.Money.payRight _ _ _ q818 _ (@HeckeWeil.Money.payLeft 188416000 q832 _ q868 q754 (@HeckeWeil.Money.payLeft 188416000 q786 _ q831 q754
                                                           (@HeckeWeil.Money.payLeaf 188416000 188416000 q754)))
                                                         let q897 := HeckeWeil.Money.scale 376832000 q754
                                                         let q898 := q818 + (q897 + q831 + q868)
                                                         have q899 := HeckeWeil.Money.payScale 18841600 10 q894 (q893 + q898) q754 (HeckeWeil.Money.payRight _ _ _ q893 _ q896)
                                                         have q901 := HeckeWeil.Money.payRight _ _ _ (q794 + (HeckeWeil.Money.scale 0 q22 + HeckeWeil.Money.scale 8192 (Real.log C))) _ (@HeckeWeil.Money.payLeft 4096 q773 _ q807 q25
                                                           (@HeckeWeil.Money.payLeaf 4096 4096 q25))
                                                         have q902 := HeckeWeil.Money.payLeft _ _ _ q898 _ (HeckeWeil.Money.payRight _ _ _ q892 _ q901)
                                                         let q903 := q773 + q807
                                                         have q904 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q22 + HeckeWeil.Money.scale 8192 (Real.log C)) _ (HeckeWeil.Money.payLeaf 0 4096 q16)
                                                         have q905 := HeckeWeil.Money.payRight _ _ _ q892 _ (HeckeWeil.Money.payLeft _ _ _ q903 _ q904)
                                                         have q906 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192 (Real.log C)) _ (HeckeWeil.Money.payLeaf 0 4096 q22)
                                                         have q907 := HeckeWeil.Money.payLeft _ _ _ q903 _ (HeckeWeil.Money.payRight _ _ _ q120 _ q906)
                                                         have q908 := HeckeWeil.Money.payLeft _ _ _ q898 _ (HeckeWeil.Money.payRight _ _ _ q892 _ q907)
                                                         have q909 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q898 _ q905) q908
                                                         have q913 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 188416000 q746) _ (HeckeWeil.Money.payLeaf 4096 4096 q751)
                                                         have q914 := HeckeWeil.Money.payLeft _ _ _ q868 _ (HeckeWeil.Money.payRight _ _ _ q897 _ q913)
                                                         let q915 := q858 + q891
                                                         let q916 := q120 + (q281 + HeckeWeil.Money.scale 8192 (Real.log C)) + q903
                                                         let q917 := q915 + q916
                                                         have q918 := HeckeWeil.Money.payRight _ _ _ q917 _ (HeckeWeil.Money.payRight _ _ _ q818 _ q914)
                                                         have q919 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 874966000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1440199315 (Real.log 1)) _
                                                           (HeckeWeil.Money.payLeaf 4096 4096 q3)
                                                         have q920 := HeckeWeil.Money.payLeft _ _ _ q916 _ (HeckeWeil.Money.payLeft _ _ _ q891 _ q919)
                                                         have q921 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q918 (HeckeWeil.Money.payLeft _ _ _ q898 _ q920)
                                                         let q922 := q897 + q788
                                                         have q923 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 188416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payLeaf 4096 4096 q741)
                                                         have q924 := HeckeWeil.Money.payRight _ _ _ q818 _ (HeckeWeil.Money.payRight _ _ _ q922 _ q923)
                                                         let q926 := q120 + q777
                                                         have q927 := HeckeWeil.Money.payRight _ _ _ q926 _ (@HeckeWeil.Money.payRight 4096 _ q807 q773 q28 (@HeckeWeil.Money.payLeft 4096 q774 _ q775 q28
                                                           (@HeckeWeil.Money.payLeaf 4096 4096 q28)))
                                                         let q928 := HeckeWeil.Money.scale 8192 q741
                                                         let q929 := q922 + (q928 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 188416000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                         let q930 := q818 + q929
                                                         have q931 := HeckeWeil.Money.payLeft _ _ _ q930 _ (HeckeWeil.Money.payRight _ _ _ q915 _ q927)
                                                         have q932 := HeckeWeil.Money.payRight _ _ _ q915 _ (@HeckeWeil.Money.payLeft 4096 q926 _ q903 _ (@HeckeWeil.Money.payRight 4096 q777 _ q120 _
                                                           (@HeckeWeil.Money.payRight 4096 _ _ q281 _ (HeckeWeil.Money.payLeaf 4096 4096 (Real.log C)))))
                                                         have q933 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q931 (HeckeWeil.Money.payLeft _ _ _ q930 _ q932)
                                                         have q934 := HeckeWeil.Money.payRight _ _ _ q926 _ (@HeckeWeil.Money.payRight 4096 _ _ q773 q31 (@HeckeWeil.Money.payRight 4096 q775 _ q774 q31
                                                           (@HeckeWeil.Money.payLeaf 4096 4096 q31)))
                                                         have q935 := HeckeWeil.Money.payLeft _ _ _ q930 _ (HeckeWeil.Money.payRight _ _ _ q915 _ q934)
                                                         have q937 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q742) _ (HeckeWeil.Money.payLeaf 0 4096 q730)
                                                         have q938 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q748) _ q937
                                                         have q939 := HeckeWeil.Money.payLeft _ _ _ q929 _ (HeckeWeil.Money.payLeft _ _ _ q784 _ q938)
                                                         let q940 := q926 + (q773 + (q774 + HeckeWeil.Money.scale 8192 q31))
                                                         let q941 := q915 + q940
                                                         let q942 := HeckeWeil.Money.scale 0 q730
                                                         have q943 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q748 + (HeckeWeil.Money.scale 0 q742 + q942)) _ (HeckeWeil.Money.payLeft _ _ _ q783 _ q584)
                                                         have q944 := HeckeWeil.Money.payRight _ _ _ q941 _ (HeckeWeil.Money.payLeft _ _ _ q929 _ q943)
                                                         have q945 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q742 + q942) _ (HeckeWeil.Money.payLeaf 0 4096 q748)
                                                         have q946 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + q783) _ q945
                                                         have q947 := HeckeWeil.Money.payRight _ _ _ q941 _ (HeckeWeil.Money.payLeft _ _ _ q929 _ q946)
                                                         let q950 := q780 + (HeckeWeil.Money.scale 0 q742 + q942)
                                                         let q951 := q950 + q784
                                                         let q952 := q951 + q929
                                                         let q953 := q941 + q952
                                                         have q954 := HeckeWeil.Money.payScale 1 4096 q953 (q941 + (q950 + (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + q783) + q929)) (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 2 0)) (@HeckeWeil.Money.payRight 4096 _ _ q941 _ (@HeckeWeil.Money.payLeft 4096 _ _ q929 _ (@HeckeWeil.Money.payRight 4096 q784 _ _ _
                                                           (HeckeWeil.Money.payLeft _ _ _ q783 _ q584))))
                                                         have q955 := HeckeWeil.Money.payLeaf 874966000 6493 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q956 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1440199315 (Real.log 1)) _ q955
                                                         have q957 := HeckeWeil.Money.payLeft _ _ _ q891 _ (HeckeWeil.Money.payRight _ _ _ q768 _ q956)
                                                         have q958 := HeckeWeil.Money.payLeft _ _ _ q952 _ (HeckeWeil.Money.payLeft _ _ _ q940 _ q957)
                                                         let q959 := q768 + (HeckeWeil.Money.scale 874972493 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1440199315 (Real.log 1)) + q891 + q940 + q952
                                                         have q960 := HeckeWeil.Money.payScale 1 6493 q953 q959 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q958
                                                         have q961 := HeckeWeil.Money.payLeaf 6493 874966000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q962 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1440199315 (Real.log 1)) _ q961
                                                         have q963 := HeckeWeil.Money.payLeft _ _ _ q891 _ (HeckeWeil.Money.payRight _ _ _ q768 _ q962)
                                                         have q964 := HeckeWeil.Money.payLeft _ _ _ q952 _ (HeckeWeil.Money.payLeft _ _ _ q940 _ q963)
                                                         let q965 := q768 + (HeckeWeil.Money.scale 6493 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1440199315 (Real.log 1)) + q891 + q940
                                                         let q966 := q965 + q952
                                                         have q967 := HeckeWeil.Money.payScale 46000 19021 q966 q959 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q964
                                                         have q968 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 188416000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q837
                                                         have q969 := HeckeWeil.Money.payRight _ _ _ q922 _ (HeckeWeil.Money.payRight _ _ _ q928 _ q968)
                                                         have q970 := HeckeWeil.Money.payRight _ _ _ q965 _ (HeckeWeil.Money.payRight _ _ _ q951 _ q969)
                                                         let q971 := q928 + (HeckeWeil.Money.scale 188416000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 188416000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                                         have q972 := HeckeWeil.Money.payScale 46000 4096 q966 (q965 + (q951 + (q922 + q971))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q970
                                                         have q973 := HeckeWeil.Money.payRight _ _ _ q951 _ (@HeckeWeil.Money.payLeft 188416000 _ q922 q971 q754 (@HeckeWeil.Money.payLeft 188416000 q786 q897 q788 q754
                                                           (@HeckeWeil.Money.payLeaf 188416000 188416000 q754)))
                                                         have q974 := HeckeWeil.Money.payLeft _ _ _ q971 _ (@HeckeWeil.Money.payRight 188416000 q788 _ q786 q746 (@HeckeWeil.Money.payLeft 188416000 _ _ q787 q746
                                                           (@HeckeWeil.Money.payLeaf 188416000 188416000 q746)))
                                                         have q975 := HeckeWeil.Money.payRight _ _ _ q965 _ (HeckeWeil.Money.payRight _ _ _ q951 _ q974)
                                                         have q979 := HeckeWeil.Money.payLeaf 0 1251783315 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                         have q980 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ (HeckeWeil.Money.payRight _ _ _ q494 _ q979)
                                                         let q981 := q786 + (HeckeWeil.Money.scale 376832000 q746 + q787)
                                                         let q982 := q981 + q971
                                                         have q983 := HeckeWeil.Money.payLeft _ _ _ q982 _ (HeckeWeil.Money.payRight _ _ _ q950 _ q980)
                                                         have q984 := HeckeWeil.Money.payLeaf 1440199315 1251783315 (Real.log 1)
                                                         have q985 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6493 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q984
                                                         have q986 := HeckeWeil.Money.payLeft _ _ _ q891 _ (HeckeWeil.Money.payRight _ _ _ q768 _ q985)
                                                         let q987 := q950 + (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (q494 + HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))))) + q982
                                                         have q988 := HeckeWeil.Money.payLeft _ _ _ q987 _ (HeckeWeil.Money.payLeft _ _ _ q940 _ q986)
                                                         have q990 := HeckeWeil.Money.payLeaf 6493 1251783315 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q991 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1440199315 (Real.log 1)) _ q990
                                                         have q992 := HeckeWeil.Money.payLeft _ _ _ q891 _ (HeckeWeil.Money.payRight _ _ _ q768 _ q991)
                                                         have q993 := HeckeWeil.Money.payLeft _ _ _ q987 _ (HeckeWeil.Money.payLeft _ _ _ q940 _ q992)
                                                         let q994 := q768 + (HeckeWeil.Money.scale 1251789808 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1440199315 (Real.log 1)) + q891 + q940
                                                         have q995 := HeckeWeil.Money.payScale 1251783315 1 (q965 + q987) (q994 + q987) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q993
                                                         have q996 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q995 (@HeckeWeil.Money.payRight 1251783315 q987 _ q994 _ q983)
                                                         have q997 := HeckeWeil.Money.payRight _ _ _ q994 _ (@HeckeWeil.Money.payRight 4096 _ q982 q951 q741 (@HeckeWeil.Money.payRight 4096 q790 q971 q981 q741
                                                           (@HeckeWeil.Money.payLeft 4096 q789 q928 _ q741 (HeckeWeil.Money.payLeaf 4096 4096 q741))))
                                                         let q998 := q981 + q790
                                                         have q999 := HeckeWeil.Money.payLeft _ _ _ q998 _ (@HeckeWeil.Money.payLeft 4096 q950 _ q784 q742 (@HeckeWeil.Money.payRight 4096 _ _ q780 q742
                                                           (@HeckeWeil.Money.payLeft 4096 _ _ q942 q742 (HeckeWeil.Money.payLeaf 0 4096 q742))))
                                                         let q1002 := q780 + (HeckeWeil.Money.scale 4096 q742 + q942)
                                                         have q1003 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1251783315 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 4096 q44)
                                                         have q1004 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q1003
                                                         have q1005 := HeckeWeil.Money.payLeft _ _ _ q998 _ (HeckeWeil.Money.payRight _ _ _ q1002 _ q1004)
                                                         have q1006 := HeckeWeil.Money.payLeaf 1251789808 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q1007 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1440199315 (Real.log 1)) _ q1006
                                                         have q1008 := HeckeWeil.Money.payLeft _ _ _ q891 _ (HeckeWeil.Money.payRight _ _ _ q768 _ q1007)
                                                         let q1009 := HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) + (HeckeWeil.Money.scale 0 q44 + HeckeWeil.Money.scale 1251783315 (Real.log (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                         let q1010 := q1002 + q1009 + q998
                                                         have q1011 := HeckeWeil.Money.payLeft _ _ _ q1010 _ (HeckeWeil.Money.payLeft _ _ _ q940 _ q1008)
                                                         let q1012 := q768 + (HeckeWeil.Money.scale 1251793904 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1440199315 (Real.log 1)) + q891
                                                         let q1013 := q1012 + q940
                                                         have q1014 := HeckeWeil.Money.payScale 4096 1 (q994 + q1010) (q1013 + q1010) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1011
                                                         have q1015 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096 q742) _ (HeckeWeil.Money.payLeaf 0 4096 q730)
                                                         have q1016 := HeckeWeil.Money.payLeft _ _ _ q1009 _ (HeckeWeil.Money.payRight _ _ _ q780 _ q1015)
                                                         have q1017 := HeckeWeil.Money.payRight _ _ _ q1013 _ (HeckeWeil.Money.payLeft _ _ _ q998 _ q1016)
                                                         have q1019 := HeckeWeil.Money.payLeaf 1251793904 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q1020 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1440199315 (Real.log 1)) _ q1019
                                                         have q1021 := HeckeWeil.Money.payLeft _ _ _ q891 _ (HeckeWeil.Money.payRight _ _ _ q768 _ q1020)
                                                         let q1022 := q926 + q776
                                                         let q1023 := q782 + q1009 + q998
                                                         have q1024 := HeckeWeil.Money.payLeft _ _ _ q1023 _ (HeckeWeil.Money.payLeft _ _ _ q1022 _ q1021)
                                                         let q1025 := q769 + q891 + q1022
                                                         have q1026 := HeckeWeil.Money.payScale 4096 1 (q1012 + q1022 + q1023) (q1025 + q1023) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1024
                                                         have q1027 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1026 (@HeckeWeil.Money.payRight 4096 q1023 _ q1025 q44 (@HeckeWeil.Money.payLeft 4096 _ q785 q998 q44
                                                           (@HeckeWeil.Money.payRight 4096 q1009 q784 q782 q44 q1004)))
                                                         have q1029 := HeckeWeil.Money.payLeft _ _ _ q790 _ (@HeckeWeil.Money.payRight 188416000 q788 _ q786 q746 (@HeckeWeil.Money.payLeft 188416000 _ _ q787 q746
                                                           (@HeckeWeil.Money.payLeaf 188416000 188416000 q746)))
                                                         have q1030 := HeckeWeil.Money.payRight _ _ _ q1025 _ (HeckeWeil.Money.payRight _ _ _ q785 _ q1029)
                                                         have q1031 := HeckeWeil.Money.payLeft _ _ _ q1022 _ (@HeckeWeil.Money.payRight 188416000 q891 _ q769 q7 (@HeckeWeil.Money.payLeft 188416000 _ q770 q771 q7
                                                           (@HeckeWeil.Money.payLeaf 0 188416000 q7)))
                                                         have q1038 := fun (q737 : q31 ≤ HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q44) (q738 : q741 ≤ q742) (q743 : Real.log 1 < HeckeWeil.Money.scale 1
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q744 : Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1)
                                                           (q745 : q746 ≤ q7) (q747 : q730 = Real.log (HeckeWeil.Money.NormLemma.qp 2 0) + q748) (q749 : q31 = q28 + Real.log C) (q750 : q741 = q751 + q3) (q752 : q25 = q16 + q22)
                                                           (q753 : q754 ≤ q746) (q755 : HeckeWeil.Money.scale 10 q754 = HeckeWeil.Money.scale 9 q11) (q756 : q11 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q7)
                                                           (q757 : q22 = Real.log C + q3) (q758 : HeckeWeil.Money.scale 19021 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0))) (q759 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) (q760 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
                                                           (q761 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                           (q762 : Real.log 1 = 0) (q763 : q751 = HeckeWeil.Money.scale 5000 q11) (q764 : q748 = -q742) (q765 : q28 = -q25) (q766 : q16 = HeckeWeil.Money.scale 400 q11) =>
                                                           have q800 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q792 _ q779) q799 (@HeckeWeil.Money.weakenEq q16 _ q766) :);
                                                           have q805 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q802 (HeckeWeil.Money.payLeft _ _ _ q792 _ q804) (@HeckeWeil.Money.flipEq q28 _ q765) :);
                                                           have q815 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q810 _ q806) q814 (HeckeWeil.Money.weakenEq _ _ q764) :);
                                                           have q827 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q824 q826 (@HeckeWeil.Money.flipEq q751 _ q763) :); have q834 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (@HeckeWeil.Money.payZero 188416000 _) q833 (HeckeWeil.Money.flipEq _ _ q762) :); have q835 := (HeckeWeil.Money.stepLL _ _ _ q815 (HeckeWeil.Money.stepLL _ _ _ q827 q834) :);
                                                           have q836 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q800 q805) q835 :); have q852 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q844 q848) (HeckeWeil.Money.payLeft _ _ _ q843 _ q851) (@HeckeWeil.Money.flipEq _ _ q761) :);
                                                           have q866 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q862 q865 (@HeckeWeil.Money.flipEq _ _ q760) :); have q877 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q870 q876
                                                           (HeckeWeil.Money.weakenEq _ _ q757) :); have q878 := (HeckeWeil.Money.stepLL _ _ _ q852 (HeckeWeil.Money.stepLL _ _ _ q866 q877) :);
                                                           have q887 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q883 (HeckeWeil.Money.payLeft _ _ _ q869 _ q886) (@HeckeWeil.Money.flipEq q11 _ q756) :);
                                                           have q900 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q895 q899 (@HeckeWeil.Money.flipEq _ _ q755) :); have q910 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q902 q909
                                                           (@HeckeWeil.Money.weakenEq q25 _ q752) :); have q911 := (HeckeWeil.Money.stepLL _ _ _ q887 (HeckeWeil.Money.stepLL _ _ _ q900 q910) :);
                                                           have q912 := (HeckeWeil.Money.stepLL _ _ _ q836 (HeckeWeil.Money.stepLL _ _ _ q878 q911) :); have q925 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q921
                                                           (HeckeWeil.Money.payRight _ _ _ q917 _ q924) (@HeckeWeil.Money.flipEq q741 _ q750) :); have q936 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q933 q935
                                                           (@HeckeWeil.Money.flipEq q31 _ q749) :); have q948 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q941 _ q939) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q944 q947)
                                                           (@HeckeWeil.Money.weakenEq q730 _ q747) :); have q949 := (HeckeWeil.Money.stepLL _ _ _ q925 (HeckeWeil.Money.stepLL _ _ _ q936 q948) :);
                                                           have q976 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q965 _ q973) q975 q753 :); have q977 := (HeckeWeil.Money.stepLL _ _ _
                                                           (HeckeWeil.Money.payLe _ _ _ _ _ _ q967 q972 q758) q976 :); have q978 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q954 q960 q759) q977 :);
                                                           have q989 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q965 _ q983) q988 q744 :); have q1000 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q997
                                                           (HeckeWeil.Money.payRight _ _ _ q994 _ q999) q738 :); have q1001 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q988 q996 q743) q1000 :);
                                                           have q1028 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 4096 _ q1013 _ q31 (@HeckeWeil.Money.payRight 4096 _ q940 q1012 q31 q934)) q1027 q737 :);
                                                           have q1032 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1030 (HeckeWeil.Money.payLeft _ _ _ q792 _ q1031) q745 :); have q1037 := (fun (q767 : q44 ≤ q731) =>
                                                           have q1018 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q994 _ q1005) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1014 q1017) q767 :);
                                                           have q1033 := (HeckeWeil.Money.stepLL _ _ _ q1018 (HeckeWeil.Money.stepLL _ _ _ q1028 q1032) :); have q1034 := (HeckeWeil.Money.stepTL _ _ _
                                                           (HeckeWeil.Money.stepTT _ _ _ q989 q1001) q1033 :); have q1035 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q949 q978) q1034 :); (HeckeWeil.Money.crash _
                                                           (HeckeWeil.Money.stepLT _ _ _ q912 q1035) :) :); (HeckeWeil.Money.refuteLe _ _ q1037 :)
                                                         let q1044 := HeckeWeil.Money.scale 2 q40
                                                         let q1045 := q718 + HeckeWeil.Money.scale 0 q38
                                                         let q1046 := q716 + q1044
                                                         let q1047 := q1045 + q1046
                                                         have q1048 := HeckeWeil.Money.payScale 2 3 q1047 (q718 + HeckeWeil.Money.scale 6 q38 + q1046) q38 (@HeckeWeil.Money.payLeft 6 _ _ _ q38 (@HeckeWeil.Money.payRight 6 _ _ q718 q38
                                                           (@HeckeWeil.Money.payLeaf 0 6 q38)))
                                                         have q1049 := HeckeWeil.Money.payScale 2 1 q1047 (q1045 + (HeckeWeil.Money.scale 4 q39 + q1044)) q39 (@HeckeWeil.Money.payRight 2 q1046 _ q1045 q39
                                                           (@HeckeWeil.Money.payLeft 2 q716 _ q1044 q39 (@HeckeWeil.Money.payLeaf 2 2 q39)))
                                                         have q1051 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ q1045 q1046 q30 (@HeckeWeil.Money.payLeft 2 _ q718 _ q30 (@HeckeWeil.Money.payLeaf 0 2 q30)))
                                                           (@HeckeWeil.Money.payRight 2 q1046 _ q1045 q39 (@HeckeWeil.Money.payLeft 2 q716 _ q1044 q39 (@HeckeWeil.Money.payLeaf 2 2 q39)))
                                                         have q1053 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 0 q30 + HeckeWeil.Money.scale 0 q38 + (q716 + HeckeWeil.Money.scale 4 q40))
                                                         have q1054 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q38) _ (HeckeWeil.Money.payLeaf 0 1 q30)
                                                         have q1055 := HeckeWeil.Money.payLeft _ _ _ (q716 + HeckeWeil.Money.scale 4 q40) _ q1054
                                                         have q1057 := HeckeWeil.Money.payZero 6 (HeckeWeil.Money.scale 1 q30 + HeckeWeil.Money.scale 0 q38 + (q716 + HeckeWeil.Money.scale 4 q40))
                                                         have q1058 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q30) _ (HeckeWeil.Money.payLeaf 0 6 q38)
                                                         have q1059 := HeckeWeil.Money.payLeft _ _ _ (q716 + HeckeWeil.Money.scale 4 q40) _ q1058
                                                         let q1061 := HeckeWeil.Money.scale 1 q30 + HeckeWeil.Money.scale 6 q38
                                                         have q1062 := HeckeWeil.Money.payScale 1 2 (q1061 + q1046) (q1061 + (q716 + HeckeWeil.Money.scale 4 q40)) q40 (@HeckeWeil.Money.payRight 2 q1046 _ _ q40
                                                           (@HeckeWeil.Money.payRight 2 q1044 _ q716 q40 (@HeckeWeil.Money.payLeaf 2 2 q40)))
                                                         have q1067 := fun (q1039 : HeckeWeil.Money.scale 1 q39 = HeckeWeil.Money.scale 3 q38) (q1040 : q40 = q40) (q1041 : 0 < q30) (q1042 : 0 < q38) =>
                                                           have q1050 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1048 q1049 (@HeckeWeil.Money.flipEq _ _ q1039) :); have q1052 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1051
                                                           (@HeckeWeil.Money.payRight 2 q1046 _ _ q40 (@HeckeWeil.Money.payRight 2 q1044 _ q716 q40 (@HeckeWeil.Money.payLeaf 2 2 q40))) (HeckeWeil.Money.flipEq _ _ q1040) :);
                                                           have q1056 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1053 q1055 q1041 :); have q1060 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1057 q1059 q1042 :); have q1066 := (fun
                                                           (q1043 : q1044 < q30) => have q1063 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1062 (@HeckeWeil.Money.payLeft 1 q1061 _ q1046 q30 (@HeckeWeil.Money.payLeft 1 _ q718 _ q30
                                                           (@HeckeWeil.Money.payLeaf 1 1 q30))) q1043 :); have q1064 := (HeckeWeil.Money.stepTT _ _ _ q1056 (HeckeWeil.Money.stepTT _ _ _ q1060 q1063) :);
                                                           have q1065 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1050 q1052) q1064 :); (HeckeWeil.Money.crash _ q1065 :) :); (HeckeWeil.Money.refuteLt _ _ q1066 :)
                                                         have q1069 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q320 _ q10 (@HeckeWeil.Money.NormLemma.co₂ _ q6 q6 _ _ (@HeckeWeil.Money.NormLemma.rr q6)
                                                           (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q6 _)) (HeckeWeil.Money.NormLemma.qp_nat 4999)
                                                         have q1070 := HeckeWeil.Money.NormLemma.tr _ _ _ q1069 (HeckeWeil.Money.NormLemma.rpnat q10 4999)
                                                         have q1071 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q320 (Nat.cast (OfNat.ofNat (nat_lit 5000)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 5000) q1070
                                                         have q1072 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q1071
                                                         have q1073 := HeckeWeil.Money.NormLemma.tr _ _ _ q1072 (HeckeWeil.Money.NormLemma.ticomm q2 q739)
                                                         have q1074 := HeckeWeil.Money.NormLemma.rr (Nat.cast (seedGridV u))
                                                         have q1075 := HeckeWeil.Money.Translate.r_le _ _ _ _ q1073 q1074
                                                         have q1076 := HeckeWeil.Money.Translate.yes _ _ q1075 (@And.left _ _ (@seedGrid_boundsV u))
                                                         have q1077 := HeckeWeil.Money.Translate.n_le _ _ _ _ q1074 (HeckeWeil.Money.NormLemma.rr (Nat.cast k))
                                                         have q1085 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast (seedGridV u))) _ (HeckeWeil.Money.payLeaf 0 1 q740)
                                                         have q1086 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast k)) _ q1085
                                                         have q1087 := HeckeWeil.Money.payLeaf 1 1 (Nat.cast (seedGridV u))
                                                         have q1088 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q740) _ q1087
                                                         have q1089 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast k)) _ q1088
                                                         have q1094 := fun (q1082 : q740 ≤ Nat.cast (seedGridV u)) (q1083 : LE.le (α := ℝ) (Nat.cast (seedGridV u)) (Nat.cast k)) =>
                                                           have q1090 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1086 q1089 q1082 :); have q1093 := (fun (q1084 : Nat.cast k < q740) => have q1091 := (HeckeWeil.Money.stepTL _ _ _
                                                           (@HeckeWeil.Money.payLt 0 _ _ _ _ q740 (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _)) (@HeckeWeil.Money.payRight 1 _ _ _ q740
                                                           (@HeckeWeil.Money.payRight 1 _ _ _ q740 (HeckeWeil.Money.payLeaf 0 1 q740))) q1084) (@HeckeWeil.Money.payLe 1 _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _
                                                           (@HeckeWeil.Money.payLeft 1 _ _ _ _ q1087)) (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _)) q1083) :); (HeckeWeil.Money.crash _
                                                           (HeckeWeil.Money.stepLT _ _ _ q1090 q1091) :) :); (HeckeWeil.Money.refuteLt _ _ q1093 :)
                                                         have q1095 := HeckeWeil.Money.protectCut _ q1094 q1076 (HeckeWeil.Money.Translate.yes _ _ q1077 hk')
                                                         have q1103 := HeckeWeil.Money.payRight _ _ _ q33 _ (@HeckeWeil.Money.payRight 32358400000000 _ q298 q37 _ (@HeckeWeil.Money.payLeft 32358400000000 _ q297 q46 _
                                                           (@HeckeWeil.Money.payLeaf 2048 32358400000000 _)))
                                                         have q1104 := HeckeWeil.Money.payLeft _ _ _ q697 _ (HeckeWeil.Money.payRight _ _ _ q702 _ q1103)
                                                         have q1105 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ (HeckeWeil.Money.payLeaf 0 32358400000000 q89)
                                                         have q1106 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + (HeckeWeil.Money.scale 2048 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 8 0)) + HeckeWeil.Money.scale 327680 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1105
                                                         have q1107 := HeckeWeil.Money.payRight _ _ _ q75 _ (HeckeWeil.Money.payRight _ _ _ q87 _ q1106)
                                                         let q1108 := q33 + (q37 + (HeckeWeil.Money.scale 2048 (Real.log q34) + q46))
                                                         have q1109 := HeckeWeil.Money.payRight _ _ _ (q702 + q1108) _ q1107
                                                         have q1113 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q88) _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast u.Y))
                                                         have q1114 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q34) _ q1113
                                                         have q1115 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Nat.cast u.Y)) _ (HeckeWeil.Money.payLeaf 1 1 q88)
                                                         have q1116 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q34) _ q1115
                                                         have q1121 := fun (q1110 : Nat.cast u.Y ≤ q88) (q1111 : q34 ≤ Nat.cast u.Y) => have q1117 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1114 q1116 q1110 :); have q1120 := (fun
                                                           (q1112 : q88 < q34) => have q1118 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ q88 q34 q1116 (@HeckeWeil.Money.payLeft 1 _ _ _ q34
                                                           (@HeckeWeil.Money.payLeaf 1 1 q34)) q1112) (@HeckeWeil.Money.payLe 1 _ _ _ q34 _ (@HeckeWeil.Money.payLeft 1 _ _ _ q34 (@HeckeWeil.Money.payLeaf 1 1 q34)) q1114 q1111) :);
                                                           (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1117 q1118) :) :); (HeckeWeil.Money.refuteLt _ _ q1120 :)
                                                         have q1122 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
                                                         have q1123 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
                                                         have q1124 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
                                                         have q1125 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                                                         have q1126 := HeckeWeil.Money.NormLemma.tr _ _ _ q1123 (HeckeWeil.Money.NormLemma.tr _ _ _ q1124 q1125)
                                                         have q1127 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) q1126
                                                         have q1128 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1127) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
                                                         have q1129 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q1128
                                                         have q1130 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
                                                         have q1131 := HeckeWeil.Money.NormLemma.tr _ _ _ q1122 (HeckeWeil.Money.NormLemma.tr _ _ _ q1129 q1130)
                                                         have q1132 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) q1131
                                                         have q1133 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q80) q1132
                                                         have q1134 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast u.Y)) q1133
                                                         have q1135 := HeckeWeil.Money.Translate.yes _ _ q1134 (y_small u)
                                                         have q1136 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q34) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.Y))
                                                         have q1137 := HeckeWeil.Money.Translate.yes _ _ q1136 (And.right (dim_bounds u))
                                                         have q1138 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q34) _ _ _ (HeckeWeil.Money.Bridge.right q88) q292 (HeckeWeil.Money.protectCut _ q1121 q1135 q1137)
                                                         have q1139 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1104 q1109 q1138
                                                         have q1140 := HeckeWeil.Money.payLeft _ _ _ q618 _ (@HeckeWeil.Money.payRight 32358399997952 _ q673 q5 _ (@HeckeWeil.Money.payLeft 32358399997952 _ _ q8 _
                                                           (@HeckeWeil.Money.payLeaf 32358402404889 32358399997952 _)))
                                                         have q1141 := HeckeWeil.Money.payLeft _ _ _ q93 _ (HeckeWeil.Money.payLeft _ _ _ q1108 _ q1140)
                                                         have q1142 := HeckeWeil.Money.payRight _ _ _ q33 _ (@HeckeWeil.Money.payRight 32358399997952 _ q47 q37 _ (@HeckeWeil.Money.payLeft 32358399997952 _ _ q46 _
                                                           (@HeckeWeil.Money.payLeaf 2048 32358399997952 _)))
                                                         have q1143 := HeckeWeil.Money.payRight _ _ _ (q9 + q618) _ q1142
                                                         have q1144 := HeckeWeil.Money.DB.logPosLe _ _ HeckeWeil.Money.DB.onePos q291
                                                         have q1145 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1141 (HeckeWeil.Money.payLeft _ _ _ q93 _ q1143) q1144
                                                         have q1149 := fun (q1 : ¬fractureV u k C (torRadiusV u C) ≤ torFluxV u) => have q351 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q350 q1) :);
                                                           have q352 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.DB.Same.nn q13 _ (@HeckeWeil.Money.DB.invSame q13) (@HeckeWeil.Money.DB.evenNN q10 15)) q351 :);
                                                           have q353 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q313 q352) :); have q354 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (HeckeWeil.Money.payRight _ _ _ q300 _ q296) q308 (HeckeWeil.Money.weakenEq _ _ q353) :); have q364 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q360
                                                           (HeckeWeil.Money.payRight _ _ _ q300 _ q363) (@HeckeWeil.Money.weakenEq _ q72 (@HeckeWeil.Money.DB.sqrtLog q71 (@HeckeWeil.Money.relax _ q71
                                                           (HeckeWeil.Money.protectCut _ q313 q352)))) :); have q365 := (HeckeWeil.Money.stepLL _ _ _ q294 (HeckeWeil.Money.stepLL _ _ _ q354 q364) :);
                                                           have q366 := (HeckeWeil.Money.stepLL _ _ _ q246 (HeckeWeil.Money.stepLL _ _ _ q280 q365) :); have q367 := (HeckeWeil.Money.stepLL _ _ _
                                                           (HeckeWeil.Money.stepLL _ _ _ q130 q199) q366 :); have q382 := (HeckeWeil.Money.protectCut _ q381 (HeckeWeil.Money.protectCut _ q313 q352) :);
                                                           have q383 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q382) :); have q384 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q300 _ q370)
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q372 q376) q383 :); have q396 := (HeckeWeil.Money.protectCut _ q395 q382 (Real.sqrt_nonneg q53) :); have q397 := (HeckeWeil.Money.weakenEq _ _
                                                           (HeckeWeil.Money.DB.mulLogP _ _ q396) :); have q398 := (HeckeWeil.Money.stepLL _ _ _ q384 (HeckeWeil.Money.payLe _ _ _ _ _ _ q376 q389 q397) :);
                                                           have q413 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ q411 q396 q412) :); have q414 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.sqrtLog _ q413) :);
                                                           have q424 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q6) (HeckeWeil.Money.protectCut _ q411 q396 q412) :); have q425 := (HeckeWeil.Money.flipEq _ _
                                                           (HeckeWeil.Money.DB.mulLogP _ _ q424) :); have q426 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q418 q420) q423 q425 :);
                                                           have q427 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q401 q405 q414) q426 :); have q456 := (HeckeWeil.Money.protectCut _ q455 q382
                                                           (HeckeWeil.Money.relax _ _ q396) :); have q457 := (HeckeWeil.Money.protectCut _ q444 (HeckeWeil.Money.protectCut _ q449 q456) :); have q458 := (HeckeWeil.Money.weakenEq _ _
                                                           (HeckeWeil.Money.DB.mulLogP _ _ q457) :); have q467 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 400 q424) (HeckeWeil.Money.DB.mulPP _ _ hC q277) :);
                                                           have q468 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q467) :); have q469 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q463
                                                           (HeckeWeil.Money.payLeft _ _ _ q438 _ q466) q468 :); have q470 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q431 q439 q458) q469 :);
                                                           have q505 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q504 q457) :); have q506 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2048 _ q474 _ q42
                                                           (@HeckeWeil.Money.payRight 2048 _ _ q465 q42 (@HeckeWeil.Money.payRight 2048 _ q461 q473 q42 q435))) q499 (HeckeWeil.Money.weakenEq _ _ q505) :);
                                                           have q517 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q24) q467 :); have q518 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q517 hC) :);
                                                           have q519 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q493 _ q509) q516 (HeckeWeil.Money.weakenEq _ _ q518) :); have q520 := (HeckeWeil.Money.stepLL _ _ _
                                                           (HeckeWeil.Money.payLe _ _ _ _ _ _ q476 q478 q490) (HeckeWeil.Money.stepLL _ _ _ q506 q519) :); have q521 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q398 q427)
                                                           (HeckeWeil.Money.stepLL _ _ _ q470 q520) :); have q577 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 8 9) q424 :); have q581 := (HeckeWeil.Money.protectCut _ q557
                                                           (HeckeWeil.Money.DB.rpLog _ _ _ q558 q559) q573 (HeckeWeil.Money.DB.logPosLe _ _ q277 q576) q577 q580 :); have q582 := (HeckeWeil.Money.flipEq _ _
                                                           (HeckeWeil.Money.DB.mulLogP _ _ q581) :); have q583 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q525 q526) q530 q582 :);
                                                           have q598 := (HeckeWeil.Money.stepLL _ _ _ q583 (HeckeWeil.Money.payLe _ _ _ _ _ _ q592 q596 q597) :); have q620 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q614
                                                           (HeckeWeil.Money.payRight _ _ _ q619 _ q617) (@HeckeWeil.Money.DB.logPosLt _ q76 (@HeckeWeil.Money.DB.Same.pos q13 _ (@HeckeWeil.Money.DB.invSame q13)
                                                           (@HeckeWeil.Money.DB.evenPos q10 30 q424)) q351) :); have q643 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q626 _ _ _ (HeckeWeil.Money.Bridge.right 1)
                                                           (HeckeWeil.Money.protectCut _ q632 q581 q265) q642 :); have q644 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q619 _ q623) q625 q643 :);
                                                           have q645 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q606 q612 q613) (HeckeWeil.Money.stepTT _ _ _ q620 q644) :);
                                                           have q668 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q81) _ _ _ (HeckeWeil.Money.Bridge.right q6) q581 q667 :); have q694 := (HeckeWeil.Money.stepLT _ _ _
                                                           (HeckeWeil.Money.payLe _ _ _ _ _ _ q648 q652 q668) q693 :); have q713 := (HeckeWeil.Money.protectCut _ q712 (HeckeWeil.Money.protectCut _ q504 q457)
                                                           (HeckeWeil.Money.DB.mulNN _ _ q479 q487) :); have q1068 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 5000 q424) q277 :);
                                                           have q1078 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q1068 q1076) (HeckeWeil.Money.Translate.yes _ _ q1077 hk') :); have q1079 := (HeckeWeil.Money.DB.Same.pos
                                                           (HeckeWeil.Money.DB.invSame (Nat.cast k)) q1078 :); have q1080 := (HeckeWeil.Money.protectCut _ q1067 (HeckeWeil.Money.DB.mulScale 2 0 q38) (HeckeWeil.Money.NormLemma.rr q40)
                                                           (HeckeWeil.Money.DB.mulPP _ _ q517 hC) q1079 :); have q1081 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q30) _ q1044 _
                                                           (@HeckeWeil.Money.Bridge.dyadic _ q40 q44 (HeckeWeil.Money.Bridge.right q40) 1) (HeckeWeil.Money.DB.mulPP _ _ q517 hC) q1080 :); have q1096 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                           (HeckeWeil.Money.Bridge.right q740) _ _ _ (HeckeWeil.Money.Bridge.right (Nat.cast k)) q1068 q1095 :); have q1097 := (HeckeWeil.Money.DB.Same.pos
                                                           (HeckeWeil.Money.DB.scaleSame 2 0 q38) q1079 :); have q1098 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 q6) q413 :);
                                                           have q1099 := (HeckeWeil.Money.protectCut _ q1038 q1081 q1096 q692 q643 (@HeckeWeil.Money.Bridge.cmpLe _ q3 q746 (@HeckeWeil.Money.Bridge.right q3) _ q6 q7
                                                           (HeckeWeil.Money.Bridge.right q6) (@HeckeWeil.Money.stepTL _ q534 q3 q577 q573) (HeckeWeil.Money.DB.logPosLe _ _ q277 q576)) (HeckeWeil.Money.DB.mulLogP _ _ q1097) q518
                                                           (HeckeWeil.Money.DB.mulLogP _ _ q1068) (HeckeWeil.Money.DB.mulLogP _ _ q467) (HeckeWeil.Money.DB.logPosLe _ _ q577 q573) (HeckeWeil.Money.DB.rpQ _ 8 9 q1098)
                                                           (HeckeWeil.Money.DB.mulLogP _ _ q424) q278 q613 q597 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) Real.log_one
                                                           (HeckeWeil.Money.DB.powLog q10 5000) (Real.log_inv (Nat.cast k)) (Real.log_inv q24) (HeckeWeil.Money.DB.powLog q10 400) :); have q1100 := (HeckeWeil.Money.protectCut _ q728
                                                           (HeckeWeil.Money.NormLemma.rr q40) (HeckeWeil.Money.protectCut _ q736 q1099 q713) :); have q1101 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q40) _ q718 _
                                                           (@HeckeWeil.Money.Bridge.dyadic _ q30 q31 (@HeckeWeil.Money.Bridge.right q30) 1) q713 q1100 :); have q1102 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                           (HeckeWeil.Money.payLeft _ _ _ q697 _ q696) q706 q1101 :); have q1146 := (HeckeWeil.Money.stepTL _ _ _ q1102 (HeckeWeil.Money.stepLL _ _ _ q1139 q1145) :);
                                                           have q1147 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q598 q645) (HeckeWeil.Money.stepTT _ _ _ q694 q1146) :); have q1148 := (HeckeWeil.Money.stepLT _ _ _ q367
                                                           (HeckeWeil.Money.stepLT _ _ _ q521 q1147) :); (HeckeWeil.Money.crash _ q1148 :)
                                                         exact Classical.byContradiction q1149)

include hm

set_option maxHeartbeats 4000000 in
lemma dist_torV {d k : ℕ} [NeZero d] [NeZero k] {hd : d ∣ u.D} {hk : k ∣ u.D}
    (hb : u.R ∣ k) (hk' : seedGridV u ≤ k) (p : PatternV u.dim hd hk)
    {C a : ℝ} (hC : 0 < C) (hb' : ∀ w, |(p.b w : ℝ)| ≤ C)
    (h : LocFitsV u (widthV u s) d a (torRadiusV u C))
    (hc : 2 * a * u.L^1000 ≤ c.span (rowsV u))
    {j : ℕˢ} (q : Pas.HP D.S (HCoordV u d j)) (hj : Sized D.n j a)
    (x : u.Γ) :
    dist (warp (t.act ((FrameV.tor J q x).test p.gate)) (c.imageV m p.start))
      (c.imageV m (p.pos (D.arena.iso x))) ≤ torStepV u := by
  obtain ⟨_,hsharp,hmatch⟩ := c.image_matchV hm _ hb p hb'
    (x := D.arena.iso x) (FrameV.localized_tor J h q hd hj x)
  have hv := FrameV.tor_valid J q hd h.1 hj x
  have ho := orbit_posV hb p (D.arena.iso x)

  have hg r := (hmatch r r le_rfl).gap_raw (rows_leV u) (c.back_imageV hm ho _ _)
    hv.good hv.pure (hv.cost.trans hc) hsharp
  have hu := (hv.eligible (H := ⊤) (g := p.gate) (fun _ => trivial)).act t
  rw [show (FrameV.tor J q x).twist _ _ = (FrameV.tor J q x).test p.gate from rfl] at hg
  simp_rw [← cut_warp hu] at hg
  refine (dist_gaussian (show 0 < u.L by (set_option backward.isDefEq.respectTransparency false in
                                          let qq2 := Real.log (Nat.cast (Param.r u.base))
                                          let qq3 := HeckeWeil.Money.NormLemma.qp 99 0 * qq2
                                          let qq4 := HeckeWeil.Money.scale 1 qq3
                                          let qq5 : ℝ := Nat.cast u.base.t
                                          let qq6 := HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq5) + HeckeWeil.Money.scale 100 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq5))
                                          let qq7 := HeckeWeil.Money.scale 0 qq2 + qq4 + qq6
                                          have qq8 := HeckeWeil.Money.payScale 1 100 qq7 (HeckeWeil.Money.scale 100 qq2 + qq4 + qq6) qq2 (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _
                                            (@HeckeWeil.Money.payLeaf 0 100 _)))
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
                                          have qq19 := HeckeWeil.Money.Translate.r_lt _ (L u) _ _ (HeckeWeil.Money.NormLemma.rr 0) (@HeckeWeil.Money.NormLemma.tr _ _ qq3 (@HeckeWeil.Money.NormLemma.co₂ _ qq2 qq2 _ _
                                            (@HeckeWeil.Money.NormLemma.rr qq2) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq2 _))
                                          have qq21 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq2) _ (HeckeWeil.Money.payLeaf 1 1 qq3)
                                          have qq22 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq5) + HeckeWeil.Money.scale 200 (Real.log
                                            (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq5)) :) _ qq21
                                          have qq23 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 0 qq2 + qq4 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq5) + HeckeWeil.Money.scale 200 (Real.log
                                            (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq5))) :)
                                          have qq24 := HeckeWeil.Money.DB.rpPos _ qq5 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                          have qq25 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                          have qq26 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                            (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq5 qq5 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr qq5)))
                                          have qq27 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ qq25 qq26) (Param.r_eq u.base)
                                          have qq28 := HeckeWeil.Money.DB.logPosLe _ _ qq24 (HeckeWeil.Money.flipEq _ _ qq27)
                                          have qq29 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 100 _ _ _ _ qq16) (@HeckeWeil.Money.payLeft 100 _ _ _ qq2 (@HeckeWeil.Money.payLeft 100 _ _ qq4 qq2
                                            (@HeckeWeil.Money.payLeaf 0 100 qq2))) qq28
                                          have qq38 := fun (qq30 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq31 : HeckeWeil.Money.scale 10000 (Real.log
                                            (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq33 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                            (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                            (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq30 :); have qq34 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                            (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq31 :);
                                            have qq37 := (fun (qq32 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq35 := (HeckeWeil.Money.stepTL _ _ _ qq34 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                            (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq32) :); (HeckeWeil.Money.crash _
                                            (HeckeWeil.Money.stepTT _ _ _ qq33 qq35) :) :); (HeckeWeil.Money.refuteLe _ _ qq37 :)
                                          have qq39 := HeckeWeil.Money.protectCut _ qq38 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                          have qq40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                          have qq41 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                            (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                            (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                          have qq42 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq41
                                          have qq43 := HeckeWeil.Money.NormLemma.tr _ _ _ qq42 (@HeckeWeil.Money.NormLemma.ti1' _)
                                          have qq44 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq43
                                          have qq45 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq44) (HeckeWeil.Money.NormLemma.rr qq5)
                                          have qq46 := HeckeWeil.Money.Translate.yes _ _ qq45 (Param.t_big u.base)
                                          have qq47 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq46
                                          have qq48 := HeckeWeil.Money.payZero 100 (HeckeWeil.Money.scale 100 qq2 + qq4 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq5) + HeckeWeil.Money.scale 100 (Real.log
                                            (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq5))) :)
                                          have qq49 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq2 + qq4) _ qq13
                                          have qq50 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq48 qq49 (HeckeWeil.Money.DB.mulPP _ _ qq39 qq47)
                                          have qq53 := fun (qq1 : ¬0 < L u) => have qq20 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ qq19 qq1) :); have qq51 := (HeckeWeil.Money.stepLT _ _ _
                                            (HeckeWeil.Money.payLe _ _ _ _ _ _ qq22 qq23 qq20) (HeckeWeil.Money.stepLT _ _ _ qq29 qq50) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq18 qq51) :)
                                          exact Classical.byContradiction qq53))
    ?_ (c.law_imageV hm ho) hg).trans ?_
  · simpa [c.law_imageV hm (p.start_orbit.mono hb)] using
      displ_warp (t.act ((FrameV.tor J q x).test p.gate)) 0 (c.imageV m p.start)
  · (set_option backward.isDefEq.respectTransparency false in
     have qq1 := @sub_neg_eq_add ℝ AddCommGroup.toDivisionAddCommMonoid.toSubtractionMonoid (L u) (L u)
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq3 := fractureV u k C (torRadiusV u C)
     let qq4 : ℝ := Nat.cast (rowsV u)
     let qq5 : ℝ := Nat.cast (cellsV u)
     have qq6 := congrFun' (@congrArg _ (ℝ → ℝ) _ _ HMul.hMul qq1) (2 * (torFluxV u + qq3 + qq3 + qq4 / qq5 + qq4 / qq5))
     have qq7 := congr (@congrArg _ (ℝ → ℝ) _ _ HMul.hMul qq1) qq6
     have qq8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 15999998)
     let qq9 := √(16000000 / L u ^ 6)
     have qq10 := @congrArg _ ℝ _ _ (HAdd.hAdd qq9) (@congrArg _ ℝ _ _ Real.sqrt qq7)
     have qq11 := congrFun' (@congrArg _ (ℝ → ℝ) _ _ HAdd.hAdd qq10) qq9
     have qq12 := congrFun' (@congrArg _ (ℝ → Prop) _ _ LE.le qq11) (torStepV u)
     let qq14 := qq9 + √((L u + L u) * ((L u + L u) * (2 * (torFluxV u + qq3 + qq3 + qq4 / qq5 + qq4 / qq5)))) + qq9
     let qq15 : ℝ := Nat.cast (Param.r u.base)
     let qq16 := Real.log qq15
     let qq17 := HeckeWeil.Money.NormLemma.qp 99 0 * qq16
     let qq18 := qq17 ^ 2
     let qq19 := qq18⁻¹
     let qq20 := Real.log qq19
     let qq21 := qq17 ^ 6
     let qq22 := Real.log qq21
     let qq23 := HeckeWeil.Money.scale 20480000 qq22
     let qq24 := qq21⁻¹
     let qq25 := Real.log qq24
     let qq26 := qq23 + HeckeWeil.Money.scale 20480000 qq25
     let qq27 := HeckeWeil.Money.scale 40960000 qq20 + qq26
     let qq28 := Real.log qq17
     let qq29 := HeckeWeil.Money.scale 122880000 qq28
     let qq30 := Real.log qq18
     have qq31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 40960000 qq30)
     have qq32 := HeckeWeil.Money.payLeft _ _ _ qq27 _ (HeckeWeil.Money.payRight _ _ _ qq29 _ qq31)
     let qq33 := Real.log qq16
     let qq34 := HeckeWeil.Money.scale 40960000 qq33
     let qq35 := HeckeWeil.Money.scale 81920000 (Real.log 1) + qq34
     let qq36 := HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637511950000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq35
     let qq37 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq36
     let qq38 := HeckeWeil.Money.NormLemma.qp 15999999 0 * qq24
     let qq39 := Real.log qq38
     let qq40 := HeckeWeil.Money.scale 20480000 qq39
     let qq41 := √qq38
     let qq42 := Real.log qq41
     let qq43 := HeckeWeil.Money.scale 40960000 qq42
     let qq44 := qq40 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0)) + qq43)
     let qq45 : ℝ := Nat.cast u.base.t
     let qq46 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq45
     let qq47 := Real.log qq46
     let qq48 := Real.log qq45
     let qq49 := HeckeWeil.Money.scale 40960000 qq47 + HeckeWeil.Money.scale 40960000 qq48
     let qq50 := HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq49
     let qq51 := qq44 + qq50
     let qq52 := qq51 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq53 := HeckeWeil.Money.payLeft _ _ _ qq52 _ (HeckeWeil.Money.payRight _ _ _ qq37 _ qq32)
     let qq54 := HeckeWeil.Money.scale 0 qq30
     let qq55 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq54
     have qq56 := HeckeWeil.Money.payLeft _ _ _ qq55 _ (HeckeWeil.Money.payLeaf 122880000 81920000 qq28)
     have qq57 := HeckeWeil.Money.payRight _ _ _ qq37 _ (HeckeWeil.Money.payLeft _ _ _ qq27 _ qq56)
     let qq58 := HeckeWeil.Money.scale 204800000 qq28
     have qq59 := HeckeWeil.Money.payScale 40960000 2 (qq37 + (qq29 + qq55 + qq27) + qq52) (qq37 + (qq58 + qq55 + qq27) + qq52) qq28 (HeckeWeil.Money.payLeft _ _ _ qq52 _ qq57)
     have qq60 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq53 qq59 (@HeckeWeil.Money.weakenEq qq30 _ (@HeckeWeil.Money.DB.powLog qq17 2))
     have qq61 := HeckeWeil.Money.payLeft _ _ _ qq52 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq37 qq30 (@HeckeWeil.Money.payLeft 40960000 _ _ qq27 qq30 (@HeckeWeil.Money.payRight 40960000 qq55 _ qq58 qq30 qq31)))
     let qq62 := HeckeWeil.Money.scale 40960000 qq30
     let qq63 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq62
     have qq64 := HeckeWeil.Money.payRight _ _ _ (qq58 + qq63) _ (@HeckeWeil.Money.payLeft 40960000 _ _ qq26 qq20 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq20))
     have qq65 := HeckeWeil.Money.payLeft _ _ _ qq52 _ (HeckeWeil.Money.payRight _ _ _ qq37 _ qq64)
     have qq66 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ qq61) qq65 (@HeckeWeil.Money.flipEq qq20 _ (@Real.log_inv qq18))
     let qq67 := HeckeWeil.Money.scale 81920000 qq20
     let qq68 := qq67 + qq26
     have qq69 := HeckeWeil.Money.payLeft _ _ _ qq68 _ (@HeckeWeil.Money.payLeft 122880000 _ qq58 qq63 qq28 (@HeckeWeil.Money.payLeaf 81920000 122880000 qq28))
     have qq70 := HeckeWeil.Money.payLeft _ _ _ qq52 _ (HeckeWeil.Money.payRight _ _ _ qq37 _ qq69)
     let qq71 := HeckeWeil.Money.scale 81920000 qq28
     let qq72 := qq71 + qq63
     have qq73 := HeckeWeil.Money.payScale 20480000 6 (qq37 + (qq72 + qq68) + qq52) (qq37 + (qq58 + qq63 + qq68) + qq52) qq28 qq70
     have qq74 := HeckeWeil.Money.payRight _ _ _ qq72 _ (@HeckeWeil.Money.payRight 20480000 qq26 _ qq67 qq22 (@HeckeWeil.Money.payLeft 20480000 qq23 _ _ qq22 (@HeckeWeil.Money.payLeaf 20480000 20480000 qq22)))
     have qq75 := HeckeWeil.Money.payLeft _ _ _ qq52 _ (HeckeWeil.Money.payRight _ _ _ qq37 _ qq74)
     have qq76 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq73 qq75 (@HeckeWeil.Money.flipEq qq22 _ (@HeckeWeil.Money.DB.powLog qq17 6))
     have qq77 := HeckeWeil.Money.stepLL _ _ _ qq60 (HeckeWeil.Money.stepLL _ _ _ qq66 qq76)
     have qq78 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 qq22) _ (HeckeWeil.Money.payLeaf 0 20480000 qq25)
     have qq79 := HeckeWeil.Money.payRight _ _ _ qq72 _ (HeckeWeil.Money.payRight _ _ _ qq67 _ qq78)
     have qq80 := HeckeWeil.Money.payLeft _ _ _ qq52 _ (HeckeWeil.Money.payRight _ _ _ qq37 _ qq79)
     let qq81 := HeckeWeil.Money.scale 0 qq25
     have qq82 := HeckeWeil.Money.payLeft _ _ _ qq81 _ (HeckeWeil.Money.payLeaf 20480000 20480000 qq22)
     have qq83 := HeckeWeil.Money.payRight _ _ _ qq72 _ (HeckeWeil.Money.payRight _ _ _ qq67 _ qq82)
     have qq84 := HeckeWeil.Money.payLeft _ _ _ qq52 _ (HeckeWeil.Money.payRight _ _ _ qq37 _ qq83)
     have qq85 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq80 (HeckeWeil.Money.payNeg _ _ _ _ qq84) (@HeckeWeil.Money.weakenEq qq25 _ (@Real.log_inv qq21))
     let qq86 := qq67 + (qq23 + qq81)
     let qq87 := qq72 + qq86
     have qq88 := HeckeWeil.Money.payLeaf 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have qq89 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq88
     have qq90 := HeckeWeil.Money.payLeft _ _ _ qq87 _ (HeckeWeil.Money.payLeft _ _ _ qq36 _ qq89)
     let qq91 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq36 + qq87
     let qq92 := qq91 + qq52
     have qq93 := HeckeWeil.Money.payScale 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq92 (qq37 + qq87 + qq52) 1 (HeckeWeil.Money.payLeft _ _ _ qq52 _ qq90)
     have qq94 := HeckeWeil.Money.payLeaf 40960000 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have qq95 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1) _ qq94
     have qq96 := HeckeWeil.Money.payLeft _ _ _ qq87 _ (HeckeWeil.Money.payLeft _ _ _ qq36 _ qq95)
     have qq97 := HeckeWeil.Money.payScale 40960000 1 qq92 (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq36 + qq87 + qq52)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq52 _ qq96)
     have qq98 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq93 qq97 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have qq99 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq100 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq99
     have qq101 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq100
     have qq102 := HeckeWeil.Money.payRight _ _ _ qq91 _ (HeckeWeil.Money.payRight _ _ _ qq51 _ qq101)
     have qq103 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq52 _ qq96) qq102 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
     have qq104 := HeckeWeil.Money.stepLL _ _ _ qq85 (HeckeWeil.Money.stepLL _ _ _ qq98 qq103)
     have qq105 := HeckeWeil.Money.payLeaf 81920000 40960000 (Real.log 1)
     have qq106 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637511950000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq34 _ qq105)
     have qq107 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq106
     have qq108 := HeckeWeil.Money.payLeft _ _ _ (qq51 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _
       (HeckeWeil.Money.payLeft _ _ _ qq87 _ qq107)
     have qq109 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 40960000 _) qq108 (HeckeWeil.Money.flipEq _ _ Real.log_one)
     have qq110 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0))
     have qq111 := HeckeWeil.Money.payRight _ _ _ qq40 _ (HeckeWeil.Money.payLeft _ _ _ qq43 _ qq110)
     have qq112 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq111)
     let qq113 := HeckeWeil.Money.scale 122880000 (Real.log 1) + qq34
     let qq114 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637511950000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq113) + qq87
     have qq115 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
     have qq116 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq115
     have qq117 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq116
     have qq118 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq117
     let qq119 := qq40 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0)) + qq43) + qq50
     have qq120 := HeckeWeil.Money.payRight _ _ _ qq114 _ (HeckeWeil.Money.payRight _ _ _ qq119 _ qq118)
     let qq121 := qq119 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq122 := qq119 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq123 := qq114 + qq122
     have qq124 := HeckeWeil.Money.payScale 20480000 1 (qq114 + qq121) qq123 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) qq120
     have qq125 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))
     have qq126 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq125
     have qq127 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)))) _ qq126
     have qq128 := HeckeWeil.Money.payRight _ _ _ qq114 _ (HeckeWeil.Money.payRight _ _ _ qq119 _ qq127)
     have qq129 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq114 _ qq112) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq124 qq128) (@HeckeWeil.Money.weakenEq _ _
       (@HeckeWeil.Money.LogConst.splitLog 15999999 15624 1 1023 rfl))
     have qq130 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637511950000 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq131 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq113 _ qq130)
     have qq132 := HeckeWeil.Money.payLeft _ _ _ qq122 _ (HeckeWeil.Money.payLeft _ _ _ qq87 _ qq131)
     let qq133 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637716750000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq113)
     have qq134 := HeckeWeil.Money.payScale 20480000 10 qq123 (qq133 + qq87 + qq122) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq132
     have qq135 := HeckeWeil.Money.payLeaf 122880000 20480000 (Real.log 1)
     have qq136 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637716750000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq34 _ qq135)
     have qq137 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq136
     have qq138 := HeckeWeil.Money.payLeft _ _ _ qq122 _ (HeckeWeil.Money.payLeft _ _ _ qq87 _ qq137)
     have qq139 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq128 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq134 qq138) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 1023 1 10 0 rfl))
     have qq140 := HeckeWeil.Money.stepLL _ _ _ qq109 (HeckeWeil.Money.stepLL _ _ _ qq129 qq139)
     have qq141 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))
     have qq142 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ qq141
     have qq143 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq142
     have qq144 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 61440000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq143
     let qq145 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637716750000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 143360000 (Real.log 1) + qq34)) + qq87
     have qq146 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payRight _ _ _ qq119 _ qq144)
     have qq147 := HeckeWeil.Money.payScale 20480000 1 (qq145 + qq121) (qq145 + (qq119 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) qq146
     have qq148 := HeckeWeil.Money.payLeaf 61440000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq149 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq148
     have qq150 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq149
     have qq151 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)))) _ qq150
     have qq152 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payRight _ _ _ qq119 _ qq151)
     have qq153 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 qq121 qq122 _ _ (HeckeWeil.Money.payRight _ _ _ qq119 _ qq118)) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq147 qq152) (@HeckeWeil.Money.weakenEq _ _
       (@HeckeWeil.Money.LogConst.splitLog 15624 624 1 24 rfl))
     have qq154 := HeckeWeil.Money.payLeaf 81920000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq155 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq154
     have qq156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq155
     have qq157 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)))) _ qq156
     have qq158 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payRight _ _ _ qq119 _ qq157)
     let qq159 := qq119 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq160 := qq119 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq161 := HeckeWeil.Money.payScale 20480000 2 (qq145 + qq159) (qq145 + qq160) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) qq158
     have qq162 := HeckeWeil.Money.payLeaf 143360000 20480000 (Real.log 1)
     have qq163 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637716750000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq34 _ qq162)
     have qq164 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq163
     have qq165 := HeckeWeil.Money.payLeft _ _ _ qq160 _ (HeckeWeil.Money.payLeft _ _ _ qq87 _ qq164)
     have qq166 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 _ _ qq145 _ (@HeckeWeil.Money.payRight 20480000 _ _ qq119 _ (@HeckeWeil.Money.payLeft 20480000 _ _ _ _ qq143)))
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq161 qq165) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 624 24 2 0 rfl))
     have qq167 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq154
     have qq168 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq167
     have qq169 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)))) _ qq168
     let qq170 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637716750000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 163840000 (Real.log 1) + qq34))
     let qq171 := qq170 + qq87
     have qq172 := HeckeWeil.Money.payRight _ _ _ qq171 _ (HeckeWeil.Money.payRight _ _ _ qq119 _ qq169)
     let qq173 := qq119 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq174 := HeckeWeil.Money.payScale 40960000 1 (qq171 + qq173) (qq171 + (qq119 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) qq172
     have qq175 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have qq176 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq175
     have qq177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq176
     have qq178 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)))) _ qq177
     have qq179 := HeckeWeil.Money.payRight _ _ _ qq171 _ (HeckeWeil.Money.payRight _ _ _ qq119 _ qq178)
     have qq180 := HeckeWeil.Money.payLeft _ _ _ qq86 _ (@HeckeWeil.Money.payRight 40960000 qq63 _ qq71 _ (@HeckeWeil.Money.payLeft 40960000 _ _ qq62 _ (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
     have qq181 := HeckeWeil.Money.payLeft _ _ _ qq173 _ (HeckeWeil.Money.payRight _ _ _ qq170 _ qq180)
     have qq182 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq174 qq179) qq181 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
     have qq183 := HeckeWeil.Money.stepLL _ _ _ qq153 (HeckeWeil.Money.stepLL _ _ _ qq166 qq182)
     have qq184 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq77 qq104) (HeckeWeil.Money.stepLL _ _ _ qq140 qq183)
     let qq185 := qq71 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq62) + qq86
     have qq186 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637634830000 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq187 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq113 _ qq186)
     have qq188 := HeckeWeil.Money.payLeft _ _ _ qq173 _ (HeckeWeil.Money.payLeft _ _ _ qq185 _ qq187)
     let qq189 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637634830000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq113) + qq185
     have qq190 := HeckeWeil.Money.payScale 40960000 2 (qq189 + qq173) (qq133 + qq185 + qq173) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq188
     have qq191 := HeckeWeil.Money.payLeaf 122880000 40960000 (Real.log 1)
     have qq192 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637716750000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq34 _ qq191)
     have qq193 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq192
     have qq194 := HeckeWeil.Money.payLeft _ _ _ qq173 _ (HeckeWeil.Money.payLeft _ _ _ qq185 _ qq193)
     have qq195 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq175
     have qq196 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq195
     have qq197 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)))) _ qq196
     have qq198 := HeckeWeil.Money.payRight _ _ _ qq189 _ (HeckeWeil.Money.payRight _ _ _ qq119 _ qq197)
     have qq199 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq190 qq194) qq198 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
     have qq200 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0))) _ (HeckeWeil.Money.payLeaf 0 40960000 qq42)
     have qq201 := HeckeWeil.Money.payLeft _ _ _ qq50 _ (HeckeWeil.Money.payRight _ _ _ qq40 _ qq200)
     have qq202 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq201
     let qq203 := HeckeWeil.Money.scale 0 qq42
     let qq204 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0)) + qq203
     have qq205 := HeckeWeil.Money.payScale 20480000 2 (qq189 + (qq40 + qq204 + qq50 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (qq189 + qq159) qq42
       (HeckeWeil.Money.payRight _ _ _ qq189 _ qq202)
     have qq206 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (@HeckeWeil.Money.payLeft 20480000 _ _ qq50 qq39 (@HeckeWeil.Money.payLeft 20480000 qq40 _ qq204 qq39 (@HeckeWeil.Money.payLeaf 20480000 20480000 qq39)))
     have qq207 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame qq21) (HeckeWeil.Money.DB.evenNN qq17 3)
     have qq208 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 15999999 0 qq24) qq207
     have qq209 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.sqrtLog _ qq208)
     have qq210 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq205 (HeckeWeil.Money.payRight _ _ _ qq189 _ qq206) qq209
     let qq211 := HeckeWeil.Money.scale 40960000 qq39 + qq204
     have qq212 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq213 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 qq47 + HeckeWeil.Money.scale 0 qq48) _ qq212
     have qq214 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (HeckeWeil.Money.payRight _ _ _ qq211 _ qq213)
     have qq215 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 qq47) _ (HeckeWeil.Money.payLeaf 0 40960000 qq48)
     have qq216 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq215
     have qq217 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (HeckeWeil.Money.payRight _ _ _ qq211 _ qq216)
     have qq218 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq189 _ qq214) (HeckeWeil.Money.payRight _ _ _ qq189 _ qq217)
     have qq219 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq48) _ (HeckeWeil.Money.payLeaf 40960000 40960000 qq47)
     have qq220 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq219
     have qq221 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (HeckeWeil.Money.payRight _ _ _ qq211 _ qq220)
     have qq230 := fun (qq222 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq223 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq225 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq222 :);
       have qq226 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
       (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq223 :); have qq229 := (fun (qq224 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq227 := (HeckeWeil.Money.stepTL _ _ _ qq226
       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq224) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepTT _ _ _ qq225 qq227) :) :); (HeckeWeil.Money.refuteLe _ _ qq229 :)
     have qq231 := HeckeWeil.Money.protectCut _ qq230 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have qq232 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq233 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have qq234 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq233
     have qq235 := HeckeWeil.Money.NormLemma.tr _ _ _ qq234 (@HeckeWeil.Money.NormLemma.ti1' _)
     have qq236 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq235
     have qq237 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq236) (HeckeWeil.Money.NormLemma.rr qq45)
     have qq238 := HeckeWeil.Money.Translate.yes _ _ qq237 (Param.t_big u.base)
     have qq239 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq238
     have qq240 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq231 qq239)
     have qq241 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq218 (HeckeWeil.Money.payRight _ _ _ qq189 _ qq221) (HeckeWeil.Money.flipEq _ _ qq240)
     have qq242 := HeckeWeil.Money.stepLL _ _ _ qq199 (HeckeWeil.Money.stepLL _ _ _ qq210 qq241)
     have qq243 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 40960000 qq33)
     have qq244 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637634830000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq243
     have qq245 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq244
     let qq246 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 81920000 qq47 + HeckeWeil.Money.scale 0 qq48)
     let qq247 := qq211 + qq246 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq248 := HeckeWeil.Money.payLeft _ _ _ qq247 _ (HeckeWeil.Money.payLeft _ _ _ qq185 _ qq245)
     have qq249 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 40960000 _ _ _ _ (@HeckeWeil.Money.payRight 40960000 qq87 qq185 _ _ qq180)) qq248
     let qq250 := HeckeWeil.Money.scale 122880000 (Real.log 1) + HeckeWeil.Money.scale 0 qq33
     let qq251 := HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637634830000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq250
     let qq252 := HeckeWeil.Money.scale 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq251
     have qq253 := HeckeWeil.Money.payRight _ _ _ qq252 _ (@HeckeWeil.Money.payLeft 40960000 qq72 _ qq86 qq28 (@HeckeWeil.Money.payLeft 40960000 qq71 qq29 qq63 qq28 (@HeckeWeil.Money.payLeaf 81920000 40960000 qq28)))
     have qq260 := fun (qq256 : qq17 ≤ 0) => have qq259 := (fun (qq257 : 0 < qq16) => have qq258 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 qq16) qq257 :); (HeckeWeil.Money.absurdLt _ _ qq258 qq256 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq259 :)
     have qq263 := fun (qq254 : 0 < qq16) => have qq262 := (fun (qq255 : qq17 ≤ 0) => HeckeWeil.Money.badPair _ _ qq254 (HeckeWeil.Money.protectCut _ qq260 qq255) :); (HeckeWeil.Money.refuteLe _ _ qq262 :)
     let qq265 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq45)
     have qq268 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq265) _ (HeckeWeil.Money.payLeaf 0 1 qq46)
     have qq269 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq16) _ qq268
     have qq270 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq46) _ (HeckeWeil.Money.payLeaf 1 1 qq265)
     have qq271 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq16) _ qq270
     have qq276 := fun (qq264 : qq265 = qq46) (qq266 : qq265 ≤ qq16) => have qq272 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq269 qq271 (HeckeWeil.Money.flipEq _ _ qq264) :); have qq275 := (fun (qq267 : qq16 < qq46) =>
       have qq273 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq265 qq16 qq271 (@HeckeWeil.Money.payLeft 1 _ _ _ qq16 (@HeckeWeil.Money.payLeaf 1 1 qq16)) qq266) (@HeckeWeil.Money.payLt 0 _ _ _ qq16 qq46
       (@HeckeWeil.Money.payLeft 1 _ _ _ qq16 (@HeckeWeil.Money.payLeaf 1 1 qq16)) qq269 qq267) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq272 qq273) :) :); (HeckeWeil.Money.refuteLt _ _ qq275 :)
     have qq277 := HeckeWeil.Money.NormLemma.ticomm qq45 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq278 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq279 := HeckeWeil.Money.DB.rpPos _ qq45 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq280 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq45 qq45
       (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq45)))
     have qq281 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq15) qq280
     have qq282 := HeckeWeil.Money.Translate.yes _ _ qq281 (Param.r_eq u.base)
     have qq283 := HeckeWeil.Money.DB.logPosLe _ _ qq279 (HeckeWeil.Money.flipEq _ _ qq282)
     have qq284 := HeckeWeil.Money.protectCut _ qq276 (HeckeWeil.Money.DB.rpLog _ _ _ qq277 qq278) qq283
     have qq285 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right qq46) _ _ _ (HeckeWeil.Money.Bridge.right qq16) (HeckeWeil.Money.DB.mulPP _ _ qq231 qq239) qq284
     have qq286 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ qq263 qq285)
     have qq287 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq249 (HeckeWeil.Money.payLeft _ _ _ qq247 _ qq253) (HeckeWeil.Money.flipEq _ _ qq286)
     have qq288 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (@HeckeWeil.Money.payLeft 20480000 _ qq211 qq246 qq39 (@HeckeWeil.Money.payLeft 20480000 qq40 _ qq204 qq39 (@HeckeWeil.Money.payLeaf 20480000 20480000 qq39)))
     let qq289 := qq29 + qq63
     let qq290 := qq252 + (qq289 + qq86)
     have qq291 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (@HeckeWeil.Money.payLeft 20480000 _ _ qq246 _ (@HeckeWeil.Money.payRight 20480000 qq204 _ qq40 _ (@HeckeWeil.Money.payLeft 20480000 _ _ qq203 _ qq110)))
     have qq292 := HeckeWeil.Money.payRight _ _ _ qq289 _ (@HeckeWeil.Money.payRight 20480000 _ qq26 qq67 qq25 (@HeckeWeil.Money.payRight 20480000 qq81 _ qq23 qq25 (HeckeWeil.Money.payLeaf 0 20480000 qq25)))
     let qq293 := qq40 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0)) + qq203)
     let qq294 := qq293 + qq246
     let qq295 := qq294 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq296 := HeckeWeil.Money.payLeft _ _ _ qq295 _ (HeckeWeil.Money.payRight _ _ _ qq252 _ qq292)
     have qq297 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq290 _ qq291) qq296
     have qq298 := HeckeWeil.Money.DB.evenPos _ 6 (HeckeWeil.Money.protectCut _ qq263 qq285)
     have qq299 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq21) qq298
     have qq300 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 15999999 0 qq24) qq299
     have qq301 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq300)
     have qq302 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq290 _ qq288) qq297 qq301
     let qq303 := qq289 + qq68
     have qq304 := HeckeWeil.Money.payLeaf 0 2838937599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1
     have qq305 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq304
     have qq306 := HeckeWeil.Money.payLeft _ _ _ qq303 _ (HeckeWeil.Money.payLeft _ _ _ qq251 _ qq305)
     let qq307 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq251 + qq303 + qq295
     have qq308 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999763708916 6931 qq307 (qq252 + qq303 + qq295) 1 (HeckeWeil.Money.payLeft _ _ _ qq295 _ qq306)
     have qq309 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637634830000 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637089160000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq310 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq250 _ qq309)
     have qq311 := HeckeWeil.Money.payLeft _ _ _ qq295 _ (HeckeWeil.Money.payLeft _ _ _ qq303 _ qq310)
     let qq312 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8191999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995274723990000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq250) + qq303 + qq295
     have qq313 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999763708916 10000 qq307 qq312 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq311
     have qq314 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq308 qq313 HeckeWeil.Money.LogConst.lower
     have qq315 := HeckeWeil.Money.stepLT _ _ _ qq287 (HeckeWeil.Money.stepLT _ _ _ qq302 qq314)
     have qq316 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637293960000 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637430030000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq250 _ qq316)
     have qq318 := HeckeWeil.Money.payLeft _ _ _ qq295 _ (HeckeWeil.Money.payLeft _ _ _ qq303 _ qq317)
     let qq319 := HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637293960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq250
     let qq320 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq319 + qq303 + qq295
     have qq321 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999763743003 10000 qq320 qq312 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq318
     have qq322 := HeckeWeil.Money.payLeaf 0 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1
     have qq323 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq322
     have qq324 := HeckeWeil.Money.payLeft _ _ _ qq303 _ (HeckeWeil.Money.payLeft _ _ _ qq319 _ qq323)
     let qq325 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq319 + qq303
     have qq326 := HeckeWeil.Money.payScale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999763743003 6932 qq320 (qq325 + qq295) 1 (HeckeWeil.Money.payLeft _ _ _ qq295 _ qq324)
     have qq327 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq321 qq326 HeckeWeil.Money.LogConst.upper
     have qq328 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (@HeckeWeil.Money.payRight 40960000 qq246 _ qq293 qq48 (@HeckeWeil.Money.payRight 40960000 _ _ _ qq48 (@HeckeWeil.Money.payRight 40960000 _ _ _ qq48 (HeckeWeil.Money.payLeaf 0 40960000 qq48))))
     have qq329 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40960000 _ qq295 qq325 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq294 _ (@HeckeWeil.Money.payLeft 40960000 _ _ _ _ qq100)))
       (HeckeWeil.Money.payRight _ _ _ qq325 _ qq328) (@HeckeWeil.Money.DB.logPosLe _ qq45 (@Real.exp_pos _) qq238)
     have qq330 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 qq48) _ (HeckeWeil.Money.payLeaf 40960000 40960000 qq47)
     have qq331 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq330
     have qq332 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
       (HeckeWeil.Money.payRight _ _ _ qq293 _ qq331)
     let qq333 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq49
     let qq334 := qq293 + qq333 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq335 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637293960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq243
     have qq336 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq335
     have qq337 := HeckeWeil.Money.payLeft _ _ _ qq334 _ (HeckeWeil.Money.payLeft _ _ _ qq303 _ qq336)
     have qq338 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq325 _ qq332) qq337 (@HeckeWeil.Money.Bridge.cmpLe _ qq46 qq47 (HeckeWeil.Money.Bridge.right qq46) _ qq16 qq33 (HeckeWeil.Money.Bridge.right qq16)
       (HeckeWeil.Money.DB.mulPP _ _ qq231 qq239) qq284)
     have qq339 := HeckeWeil.Money.stepTL _ _ _ qq327 (HeckeWeil.Money.stepLL _ _ _ qq329 qq338)
     have qq340 := HeckeWeil.Money.payRight _ _ _ qq289 _ (@HeckeWeil.Money.payLeft 40960000 _ qq67 qq26 qq20 (@HeckeWeil.Money.payLeaf 40960000 40960000 qq20))
     let qq341 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637293960000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq113)
     have qq342 := HeckeWeil.Money.payLeft _ _ _ qq334 _ (HeckeWeil.Money.payRight _ _ _ qq341 _ qq340)
     let qq343 := qq289 + qq27
     have qq344 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637293960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq345 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq113 _ qq344)
     have qq346 := HeckeWeil.Money.payLeft _ _ _ qq334 _ (HeckeWeil.Money.payLeft _ _ _ qq343 _ qq345)
     let qq347 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637334920000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq113) + qq343
     have qq348 := HeckeWeil.Money.payScale 40960000 1 (qq341 + qq343 + qq334) (qq347 + qq334) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq346
     have qq349 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0))) _ (HeckeWeil.Money.payLeaf 0 40960000 qq42)
     have qq350 := HeckeWeil.Money.payLeft _ _ _ qq333 _ (HeckeWeil.Money.payRight _ _ _ qq40 _ qq349)
     have qq351 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq350
     have qq352 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq348 (HeckeWeil.Money.payRight _ _ _ qq347 _ qq351)
     have qq353 := HeckeWeil.Money.DB.evenPos _ 2 (HeckeWeil.Money.protectCut _ qq263 qq285)
     have qq354 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq18) qq353
     let qq356 := qq17 ^ 30
     let qq357 := qq356⁻¹
     let qq358 := qq357 + qq3
     let qq359 := qq358 + qq3
     let qq360 := qq5⁻¹ * qq4
     let qq361 := qq359 + qq360
     let qq362 := qq361 + qq360
     let qq363 := qq17 + qq17
     let qq364 := qq363 * qq363
     let qq365 := qq362 * qq364
     let qq366 := HeckeWeil.Money.NormLemma.qp 1 0 * qq365
     let qq367 := √qq366
     let qq368 := qq41 + qq367
     let qq370 := qq368 + qq41
     let qq374 := HeckeWeil.Money.scale 2 qq41
     have qq375 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq367) _ (HeckeWeil.Money.payLeaf 2 1 qq41)
     have qq376 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq368 + (HeckeWeil.Money.scale 1 qq370 + HeckeWeil.Money.scale 1 qq19)) _ qq375
     have qq377 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 qq41) _ (HeckeWeil.Money.payLeaf 1 1 qq367)
     have qq378 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq368 + (HeckeWeil.Money.scale 1 qq370 + HeckeWeil.Money.scale 1 qq19)) _ qq377
     let qq380 := HeckeWeil.Money.scale 2 qq367
     have qq381 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq19) _ (HeckeWeil.Money.payLeaf 0 1 qq370)
     have qq382 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq368) _ qq381
     have qq383 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 qq41 + qq380) _ qq382
     have qq384 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq370 + HeckeWeil.Money.scale 1 qq19) _ (HeckeWeil.Money.payLeaf 0 1 qq368)
     have qq385 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 qq41 + qq380) _ qq384
     have qq386 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq368 + (HeckeWeil.Money.scale 0 qq370 + HeckeWeil.Money.scale 1 qq19)) _ (@HeckeWeil.Money.payLeft 1 _ _ qq380 qq41 (@HeckeWeil.Money.payLeaf 3 1 qq41))
     let qq388 := HeckeWeil.Money.scale 4 qq41
     let qq389 := qq388 + qq380
     have qq390 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq370) _ (HeckeWeil.Money.payLeaf 0 1 qq19)
     have qq391 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq368) _ qq390
     let qq393 := qq374 + qq380
     let qq394 := HeckeWeil.Money.scale 0 qq19
     let qq395 := HeckeWeil.Money.scale 1 qq368 + (HeckeWeil.Money.scale 1 qq370 + qq394)
     have qq396 := HeckeWeil.Money.payScale 1 2 (qq393 + qq395) (qq389 + qq395) qq41 (@HeckeWeil.Money.payLeft 2 _ qq389 _ qq41 (@HeckeWeil.Money.payLeft 2 qq374 qq388 qq380 qq41 (@HeckeWeil.Money.payLeaf 2 2 qq41)))
     have qq401 := fun (qq355 : qq368 = qq368) (qq369 : qq370 = qq370) (qq371 : qq19 < qq370) (qq372 : qq367 ≤ 0) => have qq379 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ qq368
       (@HeckeWeil.Money.payLeft 1 _ _ _ qq368 (@HeckeWeil.Money.payLeaf 0 1 qq368))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq376 qq378) (HeckeWeil.Money.weakenEq _ _ qq355) :); have qq387 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq383
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq385 qq386) (HeckeWeil.Money.weakenEq _ _ qq369) :); have qq392 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq389 _ qq391) (@HeckeWeil.Money.payRight 1 _ _ qq389 qq370
       (@HeckeWeil.Money.payRight 1 _ _ _ qq370 (@HeckeWeil.Money.payLeft 1 _ _ _ qq370 (HeckeWeil.Money.payLeaf 0 1 qq370)))) qq371 :); have qq400 := (fun (qq373 : qq374 ≤ qq19) => have qq397 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq396
       (@HeckeWeil.Money.payRight 1 qq395 _ qq393 qq19 (@HeckeWeil.Money.payRight 1 _ _ _ qq19 (@HeckeWeil.Money.payRight 1 qq394 _ _ qq19 (HeckeWeil.Money.payLeaf 0 1 qq19)))) qq373 :); have qq398 := (HeckeWeil.Money.stepLL _ _ _ qq397
       (@HeckeWeil.Money.payLe 1 _ _ _ qq367 _ (@HeckeWeil.Money.payLeft 1 _ qq393 _ qq367 (@HeckeWeil.Money.payRight 1 _ qq380 qq374 qq367 (HeckeWeil.Money.payLeaf 1 1 qq367))) (@HeckeWeil.Money.payZero 1 _) qq372) :);
       have qq399 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq379 qq387) (HeckeWeil.Money.stepTL _ _ _ qq392 qq398) :); (HeckeWeil.Money.crash _ qq399 :) :); (HeckeWeil.Money.refuteLe _ _ qq400 :)
     have qq402 := HeckeWeil.Money.Translate.rdiv 16000000 (L u ^ 6 :)
     have qq403 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq17 (@HeckeWeil.Money.NormLemma.co₂ _ qq16 qq16 _ _ (@HeckeWeil.Money.NormLemma.rr qq16) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm qq16 _)) (HeckeWeil.Money.NormLemma.qp_nat 5)
     have qq404 := HeckeWeil.Money.NormLemma.tr _ _ _ qq403 (HeckeWeil.Money.NormLemma.rpnat qq17 5)
     let qq405 := qq16 * 100
     have qq406 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq405 (Nat.cast (OfNat.ofNat (nat_lit 6)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 6) qq404
     have qq407 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 15999999) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq406)
     have qq408 := HeckeWeil.Money.NormLemma.co Real.sqrt _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq402 qq407)
     have qq409 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (@HeckeWeil.Money.NormLemma.tr qq405 _ qq17 (@HeckeWeil.Money.NormLemma.co₂ _ qq16 qq16 _ _ (@HeckeWeil.Money.NormLemma.rr qq16) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm qq16 _)) (@HeckeWeil.Money.NormLemma.tr qq405 _ qq17 (@HeckeWeil.Money.NormLemma.co₂ _ qq16 qq16 _ _ (@HeckeWeil.Money.NormLemma.rr qq16) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm qq16 _))
     have qq410 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr qq405 _ qq17 (@HeckeWeil.Money.NormLemma.co₂ _ qq16 qq16 _ _ (@HeckeWeil.Money.NormLemma.rr qq16) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm qq16 _)) (HeckeWeil.Money.NormLemma.qp_nat 29)
     have qq411 := HeckeWeil.Money.NormLemma.tr _ _ _ qq410 (HeckeWeil.Money.NormLemma.rpnat qq17 29)
     have qq412 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq405 (Nat.cast (OfNat.ofNat (nat_lit 30)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 30) qq411
     have qq413 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq412)
     have qq414 := HeckeWeil.Money.NormLemma.tr _ _ _ qq413 (HeckeWeil.Money.NormLemma.ti1' qq357)
     have qq415 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (L u ^ 30 :)) qq414
     have qq416 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq415 (HeckeWeil.Money.NormLemma.rr qq3)
     have qq417 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq416 (HeckeWeil.Money.NormLemma.rr qq3)
     have qq418 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq417 (@HeckeWeil.Money.NormLemma.tr _ _ qq360 (@HeckeWeil.Money.Translate.rdiv qq4 qq5) (@HeckeWeil.Money.NormLemma.ticomm qq4 _))
     have qq419 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq418 (@HeckeWeil.Money.NormLemma.tr _ _ qq360 (@HeckeWeil.Money.Translate.rdiv qq4 qq5) (@HeckeWeil.Money.NormLemma.ticomm qq4 _))
     have qq420 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) qq419
     have qq421 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq409 qq420
     have qq422 := HeckeWeil.Money.NormLemma.tr _ _ _ qq421 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm qq363 _) (@HeckeWeil.Money.NormLemma.tiass _ qq362 qq363))
     have qq423 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq409 qq422
     have qq424 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm qq363 _) (@HeckeWeil.Money.NormLemma.tr _ _ qq366 (@HeckeWeil.Money.NormLemma.tiass _ _ qq363) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq365
       (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.tiass qq362 qq363 qq363)))
     have qq425 := HeckeWeil.Money.NormLemma.co Real.sqrt _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq423 qq424)
     have qq426 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq408 qq425
     have qq427 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq426 qq408
     have qq428 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr qq405 _ qq17 (@HeckeWeil.Money.NormLemma.co₂ _ qq16 qq16 _ _ (@HeckeWeil.Money.NormLemma.rr qq16) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm qq16 _)) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have qq429 := HeckeWeil.Money.NormLemma.tr _ _ _ qq428 (HeckeWeil.Money.NormLemma.rpnat qq17 1)
     have qq430 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq405 (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 2) qq429
     have qq431 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq430)
     have qq432 := HeckeWeil.Money.NormLemma.tr _ _ _ qq431 (HeckeWeil.Money.NormLemma.ti1' qq19)
     have qq433 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (L u ^ 2 :)) qq432
     have qq434 := HeckeWeil.Money.Translate.r_le qq14 (torStepV u) _ _ qq427 qq433
     let qq437 := HeckeWeil.Money.scale 2 qq17
     let qq438 := qq17 ^ 70
     let qq439 := Real.log (qq438 * qq4)
     let qq440 := Real.log qq5
     let qq441 := Real.log qq438
     let qq442 := qq441 + Real.log qq4
     let qq443 := Real.log qq360
     let qq444 := Real.log qq5⁻¹
     let qq445 := qq444 + Real.log qq4
     let qq446 := Real.log qq364
     let qq447 := Real.log qq363
     let qq448 := qq447 + qq447
     let qq449 := Real.log qq365
     let qq450 := Real.log qq362
     let qq451 := qq450 + qq446
     let qq452 := Real.log qq367
     let qq453 := HeckeWeil.Money.scale 2 qq452
     let qq454 := Real.log qq366
     let qq455 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + qq449
     let qq456 := Real.log (qq15 ^ 100)
     let qq457 := Real.log (P u)
     let qq458 := HeckeWeil.Money.scale 2 qq42
     let qq459 := qq17 ^ HeckeWeil.Money.NormLemma.qp 1000000 999999
     let qq460 := HeckeWeil.Money.scale 100 qq16
     let qq461 := HeckeWeil.Money.scale 70 qq28
     let qq462 := Real.log qq357
     let qq463 := Real.log qq356
     let qq464 := -qq463
     let qq465 := HeckeWeil.Money.scale 30 qq28
     let qq466 := -qq22
     let qq467 := HeckeWeil.Money.scale 6 qq28
     let qq468 := -qq30
     let qq469 := HeckeWeil.Money.scale 2 qq28
     let qq470 := HeckeWeil.Money.scale 1 qq17
     have qq526 := fun (qq436 : (qq363 ≤ qq437) → (qq46 ≤ qq16) → (qq439 ≤ qq440) → (qq439 = qq442) → (qq443 = qq445) → (qq446 = qq448) → (qq449 = qq451) → (0 < qq362) → (qq453 = qq454) → (qq454 = qq455) → (qq456 ≤ qq457) → (qq458 = qq39) → (qq16 ≤ qq265) → (qq265 = qq46) → (Real.log
       (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq48) → (0 < qq45) → (HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) → (HeckeWeil.Money.scale 19021 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0))) → (Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) → (Real.log
       (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) → (Real.log (HeckeWeil.Money.NormLemma.qp 624 0) = HeckeWeil.Money.scale 2
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) → (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) → (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) → (Real.log
       (HeckeWeil.Money.NormLemma.qp 15999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) → (HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) → (HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) → (Real.log 1 = 0) → (qq457 ≤ qq459) → (qq3 ≤ qq357) → (qq19 < qq370) → (qq456 = qq460) → (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) → (HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) → (qq441 = qq461) → (qq370 = qq370) → (qq368 = qq368) → (qq363 = qq363) → (qq362 = qq362) → (qq361 = qq361) → (qq444 = -qq440) → @Eq Real qq359 qq359 → @Eq Real qq358 qq358 → @Eq Real qq462 qq464 → @Eq Real qq463 qq465 → @Eq Real qq25 qq466 → @Eq Real qq22 qq467 → @Eq Real qq20 qq468 → @Eq Real qq30 qq469 → @Eq Real qq470 qq460 → @LT.lt Real Real.instLT
       (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) → @LE.le Real Real.instLE qq363 (@OfNat.ofNat Real (nat_lit 0)
       (@Zero.toOfNat0 Real Real.instZero))) (qq471 : qq443 = qq445) (qq472 : qq439 ≤ qq440) (qq473 : qq439 = qq442) (qq474 : qq446 = qq448) (qq475 : 0 < qq364) (qq476 : 0 < qq363) (qq477 : qq363 ≤ qq437) (qq478 : qq46 ≤ qq16)
       (qq479 : qq456 ≤ qq457) (qq480 : qq458 = qq39) (qq481 : qq16 ≤ qq265) (qq482 : qq265 = qq46) (qq483 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq48) (qq484 : 0 < qq45) (qq485 : HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq486 : HeckeWeil.Money.scale 19021 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (qq487 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq488 : Real.log
       (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (qq489 : Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (qq490 : Real.log (HeckeWeil.Money.NormLemma.qp 15624 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (qq491 : Real.log (HeckeWeil.Money.NormLemma.qp 1023 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
       (qq492 : Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) (qq493 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq494 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq495 : Real.log 1 = 0) (qq496 : qq457 ≤ qq459)
       (qq497 : qq3 ≤ qq357) (qq498 : qq19 < qq370) (qq499 : qq456 = qq460) (qq500 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq501 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq502 : qq441 = qq461) (qq503 : qq370 = qq370) (qq504 : qq368 = qq368) (qq505 : qq363 = qq363) (qq506 : qq362 = qq362) (qq507 : qq361 = qq361) (qq508 : qq444 = -qq440) (qq509 : qq359 = qq359) (qq510 : qq358 = qq358)
       (qq511 : qq462 = qq464) (qq512 : qq463 = qq465) (qq513 : qq25 = qq466) (qq514 : qq22 = qq467) (qq515 : qq20 = qq468) (qq516 : qq30 = qq469) (qq517 : qq470 = qq460) (qq518 : @LT.lt ℝ _ 0 1) => have qq525 := (fun (qq519 : 0 < qq362) =>
       have qq520 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq519 qq475) :); have qq521 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.DB.mulPP _ _ qq519 qq475) :); have qq522 := (HeckeWeil.Money.DB.Same.nn
       (HeckeWeil.Money.DB.scaleSame 1 0 qq365) qq521 :); have qq523 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 qq365) (HeckeWeil.Money.DB.mulPP _ _ qq519 qq475) :);
       have qq524 := (qq436 qq477 qq478 qq472 qq473 qq471 qq474 qq520 qq519 (HeckeWeil.Money.DB.sqrtLog _ qq522)
       (HeckeWeil.Money.DB.mulLogP _ _ qq523) qq479 qq480 qq481 qq482 qq483 qq484 qq485 qq486 qq487 qq488 qq489 qq490 qq491 qq492 qq493 qq494 qq495 qq496 qq497 qq498 qq499 qq500 qq501 qq502 qq503 qq504 qq505 qq506 qq507 qq508 qq509 qq510 qq511 qq512 qq513 qq514 qq515 qq516 qq517 qq518 :);
       (HeckeWeil.Money.badPair _ _ qq476 qq524 :) :); (HeckeWeil.Money.refuteLt _ _ qq525 :)
     let qq533 := HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq33
     let qq534 := Real.log qq457
     let qq535 := Real.log qq459
     let qq536 := Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0) + qq25
     let qq537 := HeckeWeil.Money.scale 1000000 qq535
     let qq538 := HeckeWeil.Money.scale 1000001 qq28
     let qq539 := Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + qq33
     let qq540 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq42
     let qq543 := HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq462
     let qq545 := HeckeWeil.Money.scale 16 qq357
     let qq546 := HeckeWeil.Money.scale 4 qq360
     let qq598 := HeckeWeil.Money.scale 204800000 qq22
     let qq599 := HeckeWeil.Money.scale 204800000 qq39
     let qq600 := HeckeWeil.Money.scale 204800000 qq25 + qq599
     let qq601 := qq598 + qq600
     let qq602 := HeckeWeil.Money.scale 409600000 qq42
     let qq603 := HeckeWeil.Money.scale 10240000 qq463
     let qq604 := qq602 + qq603
     let qq605 := HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0)) + qq604
     let qq606 := qq601 + qq605
     let qq607 := HeckeWeil.Money.scale 409600000 qq30
     let qq608 := qq607 + HeckeWeil.Money.scale 409600000 qq20
     have qq609 := HeckeWeil.Money.payLeft _ _ _ qq608 _ (HeckeWeil.Money.payLeaf 716800000 819200000 qq28)
     have qq610 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1))) _ qq609
     let qq611 := HeckeWeil.Money.scale 10240000 qq462 + (HeckeWeil.Money.scale 10240000 qq444 + HeckeWeil.Money.scale 10240000 qq440)
     let qq612 := HeckeWeil.Money.scale 10240000 (Real.log qq4) + HeckeWeil.Money.scale 10240000 qq450
     let qq613 := HeckeWeil.Money.scale 10240000 qq443 + qq612
     let qq614 := HeckeWeil.Money.scale 10240000 qq441
     let qq615 := HeckeWeil.Money.scale 10240000 qq439
     let qq616 := qq615 + HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
     let qq617 := qq614 + qq616 + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 614400000
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
     let qq618 := qq611 + qq613 + qq617
     have qq619 := HeckeWeil.Money.payLeft _ _ _ qq618 _ (HeckeWeil.Money.payLeft _ _ _ qq606 _ qq610)
     let qq620 := HeckeWeil.Money.scale 716800000 qq28
     let qq621 := HeckeWeil.Money.scale 1536000000 qq28
     have qq622 := HeckeWeil.Money.payScale 409600000 2 (HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000
       (Real.log 1)) + (qq620 + qq608) + qq606 + qq618) (HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000
       (Real.log 1)) + (qq621 + qq608) + qq606 + qq618) qq28 qq619
     have qq623 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1))) _
       (@HeckeWeil.Money.payRight 409600000 qq608 _ qq620 qq30 (@HeckeWeil.Money.payLeft 409600000 qq607 _ _ qq30 (@HeckeWeil.Money.payLeaf 409600000 409600000 qq30)))
     have qq624 := HeckeWeil.Money.payLeft _ _ _ qq618 _ (HeckeWeil.Money.payLeft _ _ _ qq606 _ qq623)
     have qq626 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819200000 qq30) _ (HeckeWeil.Money.payLeaf 0 409600000 qq20)
     have qq627 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1))) _
       (HeckeWeil.Money.payRight _ _ _ qq620 _ qq626)
     have qq628 := HeckeWeil.Money.payLeft _ _ _ qq618 _ (HeckeWeil.Money.payLeft _ _ _ qq606 _ qq627)
     let qq629 := HeckeWeil.Money.scale 0 qq20
     have qq630 := HeckeWeil.Money.payLeft _ _ _ qq629 _ (HeckeWeil.Money.payLeaf 409600000 409600000 qq30)
     have qq631 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1))) _
       (HeckeWeil.Money.payRight _ _ _ qq620 _ qq630)
     have qq632 := HeckeWeil.Money.payLeft _ _ _ qq618 _ (HeckeWeil.Money.payLeft _ _ _ qq606 _ qq631)
     let qq634 := qq607 + qq629
     let qq635 := HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1)) + (qq620 + qq634)
     have qq636 := HeckeWeil.Money.payRight _ _ _ qq635 _ (@HeckeWeil.Money.payLeft 204800000 _ qq601 qq605 qq22 (@HeckeWeil.Money.payLeft 204800000 _ qq598 qq600 qq22 (@HeckeWeil.Money.payLeaf 0 204800000 qq22)))
     let qq637 := HeckeWeil.Money.scale 0 qq22
     let qq638 := qq637 + qq600 + qq605
     have qq639 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1))) _
       (@HeckeWeil.Money.payLeft 1228800000 qq620 _ qq634 qq28 (@HeckeWeil.Money.payLeaf 716800000 1228800000 qq28))
     have qq640 := HeckeWeil.Money.payLeft _ _ _ qq618 _ (HeckeWeil.Money.payLeft _ _ _ qq638 _ qq639)
     let qq641 := HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1)) + (HeckeWeil.Money.scale 1945600000 qq28 + qq634)
     have qq642 := HeckeWeil.Money.payScale 204800000 6 (qq635 + qq638 + qq618) (qq641 + qq638 + qq618) qq28 qq640
     have qq645 := HeckeWeil.Money.payRight _ _ _ qq641 _ (@HeckeWeil.Money.payLeft 204800000 _ qq601 qq605 qq22 (@HeckeWeil.Money.payLeft 204800000 qq637 qq598 qq600 qq22 (@HeckeWeil.Money.payLeaf 0 204800000 qq22)))
     have qq646 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq618 _ qq645)
     have qq647 := HeckeWeil.Money.payLeft _ _ _ qq605 _ (@HeckeWeil.Money.payRight 204800000 qq600 _ qq598 qq25 (@HeckeWeil.Money.payLeft 204800000 _ _ qq599 qq25 (@HeckeWeil.Money.payLeaf 204800000 204800000 qq25)))
     have qq648 := HeckeWeil.Money.payLeft _ _ _ qq618 _ (HeckeWeil.Money.payRight _ _ _ qq641 _ qq647)
     let qq650 := HeckeWeil.Money.scale 409600000 qq25
     let qq651 := qq598 + (qq650 + qq599)
     have qq652 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0))) _ (@HeckeWeil.Money.payRight 10240000 _ qq603 qq602 qq463 (@HeckeWeil.Money.payLeaf 0 10240000 qq463))
     have qq653 := HeckeWeil.Money.payRight _ _ _ qq641 _ (HeckeWeil.Money.payRight _ _ _ qq651 _ qq652)
     let qq654 := qq651 + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0)) + (qq602 + HeckeWeil.Money.scale 0 qq463))
     have qq655 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1))) _
       (@HeckeWeil.Money.payLeft 307200000 _ _ qq634 qq28 (@HeckeWeil.Money.payLeaf 1945600000 307200000 qq28))
     have qq656 := HeckeWeil.Money.payLeft _ _ _ qq618 _ (HeckeWeil.Money.payLeft _ _ _ qq654 _ qq655)
     let qq657 := HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1)) + (HeckeWeil.Money.scale 2252800000 qq28 + qq634)
     have qq658 := HeckeWeil.Money.payScale 10240000 30 (qq641 + qq654 + qq618) (qq657 + qq654 + qq618) qq28 qq656
     have qq660 := HeckeWeil.Money.payLeft _ _ _ qq617 _ (@HeckeWeil.Money.payLeft 10240000 qq611 _ qq613 qq462 (@HeckeWeil.Money.payLeft 10240000 _ _ _ qq462 (@HeckeWeil.Money.payLeaf 10240000 10240000 qq462)))
     let qq661 := qq651 + qq605
     let qq662 := qq657 + qq661
     let qq665 := HeckeWeil.Money.scale 20480000 qq462
     have qq666 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 qq440) _ (HeckeWeil.Money.payLeaf 0 10240000 qq444)
     have qq667 := HeckeWeil.Money.payLeft _ _ _ qq613 _ (HeckeWeil.Money.payRight _ _ _ qq665 _ qq666)
     have qq668 := HeckeWeil.Money.payRight _ _ _ qq662 _ (HeckeWeil.Money.payLeft _ _ _ qq617 _ qq667)
     have qq669 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq444) _ (HeckeWeil.Money.payLeaf 0 10240000 qq440)
     have qq670 := HeckeWeil.Money.payLeft _ _ _ qq613 _ (HeckeWeil.Money.payRight _ _ _ qq665 _ qq669)
     have qq671 := HeckeWeil.Money.payRight _ _ _ qq662 _ (HeckeWeil.Money.payLeft _ _ _ qq617 _ qq670)
     have qq673 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1))) _
       (@HeckeWeil.Money.payLeft 716800000 qq621 _ qq634 qq28 (@HeckeWeil.Money.payLeaf 1536000000 716800000 qq28))
     let qq674 := qq665 + (HeckeWeil.Money.scale 0 qq444 + HeckeWeil.Money.scale 0 qq440) + qq613
     let qq675 := qq674 + qq617
     have qq676 := HeckeWeil.Money.payLeft _ _ _ qq675 _ (HeckeWeil.Money.payLeft _ _ _ qq661 _ qq673)
     let qq677 := qq621 + qq634
     let qq678 := HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1)) + qq677
     let qq679 := qq678 + qq661
     have qq680 := HeckeWeil.Money.payScale 10240000 70 (qq679 + qq675) (qq662 + qq675) qq28 qq676
     have qq681 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 204800000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 614400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ (@HeckeWeil.Money.payLeft 10240000 qq614 _ qq616 qq441 (@HeckeWeil.Money.payLeaf 10240000 10240000 qq441))
     have qq682 := HeckeWeil.Money.payRight _ _ _ qq679 _ (HeckeWeil.Money.payRight _ _ _ qq674 _ qq681)
     have qq684 := HeckeWeil.Money.payLeaf 409600000 409600000 (Real.log 1)
     have qq685 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq684
     have qq686 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27582215000436 1) _ qq685
     have qq687 := HeckeWeil.Money.payLeft _ _ _ qq661 _ (HeckeWeil.Money.payLeft _ _ _ qq677 _ qq686)
     let qq688 := HeckeWeil.Money.scale 20480000 qq441
     let qq689 := qq688 + qq616
     have qq690 := HeckeWeil.Money.payLeft _ _ _ (qq674 + (qq689 + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 204800000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 614400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))) _ qq687
     have qq693 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 614400000
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ (@HeckeWeil.Money.payRight 204800000 _ qq616 qq688 _ (@HeckeWeil.Money.payRight 204800000 _ _ qq615 _ (@HeckeWeil.Money.payLeaf 0 204800000 _)))
     let qq694 := HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 819200000 (Real.log 1)) + qq677
     let qq695 := qq694 + qq661
     have qq696 := HeckeWeil.Money.payRight _ _ _ qq695 _ (HeckeWeil.Money.payRight _ _ _ qq674 _ qq693)
     let qq697 := qq688 + (qq615 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))
     let qq698 := qq674 + (qq697 + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 614400000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)))))
     have qq699 := HeckeWeil.Money.payScale 204800000 1 (qq695 + qq698) (qq695 + (qq674 + (qq689 + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 614400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) qq696
     have qq700 := HeckeWeil.Money.payLeaf 0 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))
     have qq701 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 614400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq700
     have qq702 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq701
     have qq703 := HeckeWeil.Money.payRight _ _ _ qq674 _ (HeckeWeil.Money.payRight _ _ _ qq689 _ qq702)
     have qq704 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq699 (HeckeWeil.Money.payRight _ _ _ qq695 _ qq703)
     have qq705 := HeckeWeil.Money.payRight _ _ _ qq694 _ (@HeckeWeil.Money.payRight 204800000 qq605 _ qq651 _ (@HeckeWeil.Money.payLeft 204800000 _ _ qq604 _ (@HeckeWeil.Money.payLeaf 204800000 204800000 _)))
     have qq707 := HeckeWeil.Money.payLeaf 39793406040000 2048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq708 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 614400000 (Real.log 1)) _ qq707
     have qq709 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27582215000436 1) _ qq708
     let qq710 := HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0)) + qq604
     let qq711 := qq651 + qq710
     have qq712 := HeckeWeil.Money.payLeft _ _ _ qq711 _ (HeckeWeil.Money.payLeft _ _ _ qq677 _ qq709)
     let qq713 := HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39793406040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 614400000 (Real.log 1)) + qq677 + qq711
     have qq714 := HeckeWeil.Money.payScale 204800000 10 (qq713 + qq698) (HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 614400000
       (Real.log 1)) + qq677 + qq711 + qq698) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq698 _ qq712)
     have qq715 := HeckeWeil.Money.payLeaf 614400000 204800000 (Real.log 1)
     have qq716 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq715
     have qq717 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27582215000436 1) _ qq716
     have qq718 := HeckeWeil.Money.payLeft _ _ _ qq711 _ (HeckeWeil.Money.payLeft _ _ _ qq677 _ qq717)
     have qq719 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq714 (HeckeWeil.Money.payLeft _ _ _ qq698 _ qq718)
     have qq721 := HeckeWeil.Money.payLeaf 0 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))
     have qq722 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq721
     have qq723 := HeckeWeil.Money.payRight _ _ _ qq674 _ (HeckeWeil.Money.payRight _ _ _ qq697 _ qq722)
     have qq724 := HeckeWeil.Money.payScale 204800000 1 (qq713 + (qq674 + (qq697 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 204800000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (qq713 + (qq674 + (qq697 + (HeckeWeil.Money.scale 204800000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) (HeckeWeil.Money.payRight _ _ _ qq713 _ qq723)
     have qq725 := HeckeWeil.Money.payLeaf 409600000 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq726 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq725
     have qq727 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq726
     have qq728 := HeckeWeil.Money.payRight _ _ _ qq674 _ (HeckeWeil.Money.payRight _ _ _ qq697 _ qq727)
     have qq729 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq724 (HeckeWeil.Money.payRight _ _ _ qq713 _ qq728)
     have qq730 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 409600000
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ (@HeckeWeil.Money.payRight 204800000 _ qq616 qq688 _ (@HeckeWeil.Money.payRight 204800000 _ _ qq615 _ (@HeckeWeil.Money.payLeaf 0 204800000 _)))
     have qq731 := HeckeWeil.Money.payRight _ _ _ qq713 _ (HeckeWeil.Money.payRight _ _ _ qq674 _ qq730)
     have qq735 := HeckeWeil.Money.payLeaf 0 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq736 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq735
     have qq737 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq736
     have qq738 := HeckeWeil.Money.payRight _ _ _ qq674 _ (HeckeWeil.Money.payRight _ _ _ qq689 _ qq737)
     let qq739 := HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39793406040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1)) + qq677
     let qq740 := qq739 + qq711
     let qq741 := qq674 + (qq689 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 409600000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)))))
     have qq742 := HeckeWeil.Money.payScale 204800000 2 (qq740 + (qq674 + (qq689 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 204800000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (qq740 + qq741) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq740 _ qq738)
     have qq743 := HeckeWeil.Money.payLeaf 409600000 204800000 (Real.log 1)
     have qq744 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 39793406040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq743
     have qq745 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27582215000436 1) _ qq744
     have qq746 := HeckeWeil.Money.payLeft _ _ _ qq711 _ (HeckeWeil.Money.payLeft _ _ _ qq677 _ qq745)
     have qq747 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq742 (HeckeWeil.Money.payLeft _ _ _ qq741 _ qq746)
     have qq748 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq721
     have qq749 := HeckeWeil.Money.payRight _ _ _ qq674 _ (HeckeWeil.Money.payRight _ _ _ qq689 _ qq748)
     have qq751 := HeckeWeil.Money.payLeft _ _ _ qq710 _ (@HeckeWeil.Money.payRight 204800000 _ _ qq598 qq39 (@HeckeWeil.Money.payRight 204800000 _ qq599 qq650 qq39 (@HeckeWeil.Money.payLeaf 0 204800000 qq39)))
     let qq752 := qq689 + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0))))
     let qq753 := qq674 + qq752
     have qq754 := HeckeWeil.Money.payLeft _ _ _ qq753 _ (HeckeWeil.Money.payRight _ _ _ qq739 _ qq751)
     let qq755 := HeckeWeil.Money.scale 0 qq39
     let qq756 := qq598 + (qq650 + qq755)
     have qq757 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0))) _ (@HeckeWeil.Money.payLeft 409600000 qq602 _ qq603 qq42
       (@HeckeWeil.Money.payLeaf 409600000 409600000 qq42))
     have qq758 := HeckeWeil.Money.payRight _ _ _ qq739 _ (HeckeWeil.Money.payRight _ _ _ qq756 _ qq757)
     let qq759 := HeckeWeil.Money.scale 819200000 qq42 + qq603
     let qq760 := HeckeWeil.Money.scale 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0)) + qq759
     let qq761 := qq739 + (qq756 + qq760)
     have qq762 := HeckeWeil.Money.payScale 204800000 2 (qq739 + (qq756 + qq710) + qq753) (qq761 + qq753) qq42 (HeckeWeil.Money.payLeft _ _ _ qq753 _ qq758)
     have qq764 := HeckeWeil.Money.payRight _ _ _ (qq665 + (HeckeWeil.Money.scale 0 qq444 + HeckeWeil.Money.scale 0 qq440)) _ (@HeckeWeil.Money.payLeft 10240000 _ _ qq612 qq443 (@HeckeWeil.Money.payLeaf 0 10240000 qq443))
     have qq765 := HeckeWeil.Money.payRight _ _ _ qq761 _ (HeckeWeil.Money.payLeft _ _ _ qq752 _ qq764)
     let qq766 := HeckeWeil.Money.scale 0 qq443 + qq612
     have qq767 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq440) _ (HeckeWeil.Money.payLeaf 0 10240000 qq444)
     have qq768 := HeckeWeil.Money.payLeft _ _ _ qq766 _ (HeckeWeil.Money.payRight _ _ _ qq665 _ qq767)
     have qq769 := HeckeWeil.Money.payRight _ _ _ qq761 _ (HeckeWeil.Money.payLeft _ _ _ qq752 _ qq768)
     let qq770 := qq665 + (HeckeWeil.Money.scale 10240000 qq444 + HeckeWeil.Money.scale 0 qq440)
     have qq771 := HeckeWeil.Money.payLeaf 10240000 10240000 (Real.log qq4)
     have qq772 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10240000 qq450) _ qq771
     have qq773 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq443) _ qq772
     have qq774 := HeckeWeil.Money.payLeft _ _ _ qq752 _ (HeckeWeil.Money.payRight _ _ _ qq770 _ qq773)
     have qq775 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq769 (HeckeWeil.Money.payRight _ _ _ qq761 _ qq774)
     let qq778 := qq770 + qq766
     have qq779 := HeckeWeil.Money.payLeft _ _ _ qq616 _ (HeckeWeil.Money.payLeaf 10240000 10240000 qq441)
     have qq780 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 0
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ qq779
     have qq781 := HeckeWeil.Money.payRight _ _ _ qq761 _ (HeckeWeil.Money.payRight _ _ _ qq778 _ qq780)
     have qq782 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq781 (HeckeWeil.Money.payRight _ _ _ qq761 _ qq774)
     have qq783 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 0
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ (@HeckeWeil.Money.payRight 10240000 qq616 _ qq614 qq439 (@HeckeWeil.Money.payLeft 10240000 qq615 _ _ qq439 (@HeckeWeil.Money.payLeaf 10240000 10240000 qq439)))
     have qq784 := HeckeWeil.Money.payRight _ _ _ qq761 _ (HeckeWeil.Money.payRight _ _ _ qq778 _ qq783)
     have qq786 := HeckeWeil.Money.payLeaf 204800000 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0))
     have qq787 := HeckeWeil.Money.payRight _ _ _ (qq598 + (HeckeWeil.Money.scale 204800000 qq25 + qq755)) _ (HeckeWeil.Money.payLeft _ _ _ qq759 _ qq786)
     let qq788 := qq614 + (HeckeWeil.Money.scale 20480000 qq439 + HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))
     let qq789 := qq778 + (qq788 + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)))))
     have qq790 := HeckeWeil.Money.payLeft _ _ _ qq789 _ (HeckeWeil.Money.payRight _ _ _ qq739 _ qq787)
     have qq791 := HeckeWeil.Money.payLeft _ _ _ qq760 _ (@HeckeWeil.Money.payRight 204800000 _ _ qq598 qq25 (@HeckeWeil.Money.payLeft 204800000 _ qq650 qq755 qq25 (@HeckeWeil.Money.payLeaf 204800000 204800000 qq25)))
     have qq792 := HeckeWeil.Money.payLeft _ _ _ qq789 _ (HeckeWeil.Money.payRight _ _ _ qq739 _ qq791)
     let qq793 := HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0)) + qq759
     have qq794 := HeckeWeil.Money.payLeft _ _ _ qq793 _ (@HeckeWeil.Money.payRight 204800000 _ qq600 qq598 qq39 (@HeckeWeil.Money.payRight 204800000 qq755 qq599 _ qq39 (@HeckeWeil.Money.payLeaf 0 204800000 qq39)))
     have qq795 := HeckeWeil.Money.payLeft _ _ _ qq789 _ (HeckeWeil.Money.payRight _ _ _ qq739 _ qq794)
     let qq801 := qq601 + qq793
     have qq802 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 39793406040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 27582215000436 1)
     have qq803 := HeckeWeil.Money.payLeft _ _ _ qq801 _ (HeckeWeil.Money.payLeft _ _ _ qq677 _ qq802)
     let qq804 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 39793406040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1)) + qq677 + qq801 + qq789
     have qq805 := HeckeWeil.Money.payScale 3979543356 6931 qq804 (qq739 + qq801 + qq789) 1 (HeckeWeil.Money.payLeft _ _ _ qq789 _ qq803)
     have qq806 := HeckeWeil.Money.payLeaf 39793406040000 39795433560000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq807 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 409600000 (Real.log 1)) _ qq806
     have qq808 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq807
     have qq809 := HeckeWeil.Money.payLeft _ _ _ qq801 _ (HeckeWeil.Money.payLeft _ _ _ qq677 _ qq808)
     let qq810 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 79588839600000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1)) + qq677 + qq801 + qq789
     have qq811 := HeckeWeil.Money.payScale 3979543356 10000 qq804 qq810 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq789 _ qq809)
     have qq814 := HeckeWeil.Money.payLeaf 39799146870000 39789692730000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq815 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 409600000 (Real.log 1)) _ qq814
     have qq816 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq815
     have qq817 := HeckeWeil.Money.payLeft _ _ _ qq801 _ (HeckeWeil.Money.payLeft _ _ _ qq677 _ qq816)
     let qq818 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 39799146870000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1)) + qq677 + qq801 + qq789
     have qq819 := HeckeWeil.Money.payScale 3978969273 10000 qq818 qq810 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq789 _ qq817)
     have qq820 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 39799146870000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 27582215000436 1)
     have qq821 := HeckeWeil.Money.payLeft _ _ _ qq801 _ (HeckeWeil.Money.payLeft _ _ _ qq677 _ qq820)
     let qq822 := HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39799146870000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1)) + qq677 + qq801 + qq789
     have qq823 := HeckeWeil.Money.payScale 3978969273 6932 qq818 qq822 1 (HeckeWeil.Money.payLeft _ _ _ qq789 _ qq821)
     have qq825 := HeckeWeil.Money.payLeaf 39796293720000 2853150000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq826 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 409600000 (Real.log 1)) _ qq825
     have qq827 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27582215000436 1) _ qq826
     have qq828 := HeckeWeil.Money.payLeft _ _ _ qq801 _ (HeckeWeil.Money.payLeft _ _ _ qq677 _ qq827)
     let qq829 := HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39796293720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1)) + qq677 + qq801
     let qq830 := qq829 + qq789
     have qq831 := HeckeWeil.Money.payScale 150000 19021 qq830 qq822 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq789 _ qq828)
     have qq832 := HeckeWeil.Money.payLeaf 0 614400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq833 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq832
     have qq834 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq833
     have qq835 := HeckeWeil.Money.payRight _ _ _ qq778 _ (HeckeWeil.Money.payRight _ _ _ qq788 _ qq834)
     have qq836 := HeckeWeil.Money.payScale 150000 4096 qq830 (qq829 + (qq778 + (qq788 + (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 204800000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 614400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq829 _ qq835)
     have qq838 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + (HeckeWeil.Money.scale 204800000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + HeckeWeil.Money.scale 614400000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ (@HeckeWeil.Money.payRight 10240000 qq616 _ qq614 qq439 (@HeckeWeil.Money.payLeft 10240000 qq615 _ _ qq439
       (@HeckeWeil.Money.payLeaf 10240000 10240000 qq439)))
     have qq839 := HeckeWeil.Money.payRight _ _ _ qq829 _ (HeckeWeil.Money.payRight _ _ _ qq778 _ qq838)
     have qq840 := HeckeWeil.Money.payLeft _ _ _ qq617 _ (@HeckeWeil.Money.payLeft 10240000 qq770 _ qq766 qq440 (@HeckeWeil.Money.payRight 10240000 _ _ qq665 qq440 (@HeckeWeil.Money.payRight 10240000 _ _ _ qq440
       (HeckeWeil.Money.payLeaf 0 10240000 qq440))))
     have qq843 := HeckeWeil.Money.payLeaf 39796252760000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq844 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 409600000 (Real.log 1)) _ qq843
     have qq845 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27582215000436 1) _ qq844
     have qq846 := HeckeWeil.Money.payLeft _ _ _ qq801 _ (HeckeWeil.Money.payLeft _ _ _ qq677 _ qq845)
     let qq847 := qq611 + qq766 + qq617
     let qq848 := HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39796252760000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1)) + qq677 + qq801
     let qq849 := qq848 + qq847
     have qq850 := HeckeWeil.Money.payScale 10240000 4 qq849 (qq829 + qq847) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq847 _ qq846)
     have qq851 := HeckeWeil.Money.payLeft _ _ _ qq617 _ (@HeckeWeil.Money.payLeft 10240000 qq611 _ qq766 qq462 (@HeckeWeil.Money.payLeft 10240000 _ qq665 _ qq462 (@HeckeWeil.Money.payLeaf 10240000 10240000 qq462)))
     have qq852 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq850 (HeckeWeil.Money.payRight _ _ _ qq829 _ qq851)
     have qq853 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10240000 (Real.log qq4)) _ (HeckeWeil.Money.payLeaf 10240000 10240000 qq450)
     have qq854 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq443) _ qq853
     have qq855 := HeckeWeil.Money.payLeft _ _ _ qq617 _ (HeckeWeil.Money.payRight _ _ _ qq611 _ qq854)
     have qq863 := fun (qq858 : qq540 < qq20) (qq859 : 0 < qq19) => have qq862 := (fun (qq860 : qq19 ≤ qq388) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ qq19 qq20 (HeckeWeil.Money.Bridge.right qq19) _ qq388 qq540
       (@HeckeWeil.Money.Bridge.dyadic _ qq41 qq42 (@HeckeWeil.Money.Bridge.right qq41) 2) qq859 qq860) qq858 :); (HeckeWeil.Money.refuteLe _ _ qq862 :)
     have qq864 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq870 := fun (qq865 : 0 ≤ qq46) (qq866 : 0 < qq45) => have qq869 := (fun (qq867 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ qq867 qq866) qq865 :);
       (HeckeWeil.Money.refuteLt _ _ qq869 :)
     have qq878 := fun (qq874 : 0 < qq17) => have qq877 := (fun (qq875 : qq16 ≤ 0) => have qq876 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 qq16) qq875 :); (HeckeWeil.Money.absurdLe _ _ qq876 qq874 :) :);
       (HeckeWeil.Money.refuteLe _ _ qq877 :)
     have qq890 := HeckeWeil.Money.payLeaf 39796252760000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq891 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 409600000 (Real.log 1)) _ qq890
     have qq892 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27582215000436 1) _ qq891
     have qq893 := HeckeWeil.Money.payLeft _ _ _ qq801 _ (HeckeWeil.Money.payLeft _ _ _ qq677 _ qq892)
     let qq894 := HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39796273240000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1)) + qq677
     let qq895 := qq894 + qq801
     have qq896 := HeckeWeil.Money.payScale 10240000 2 qq849 (qq895 + qq847) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq847 _ qq893)
     have qq897 := HeckeWeil.Money.payRight _ _ _ qq611 _ (@HeckeWeil.Money.payLeft 10240000 _ _ qq612 qq443 (@HeckeWeil.Money.payLeaf 0 10240000 qq443))
     have qq898 := HeckeWeil.Money.payRight _ _ _ qq895 _ (HeckeWeil.Money.payLeft _ _ _ qq617 _ qq897)
     have qq906 := fun (qq901 : qq543 < qq450) (qq902 : 0 < qq362) => have qq905 := (fun (qq903 : qq362 ≤ qq545) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ qq362 qq450 (HeckeWeil.Money.Bridge.right qq362) _ qq545 qq543
       (@HeckeWeil.Money.Bridge.dyadic _ qq357 qq462 (@HeckeWeil.Money.Bridge.right qq357) 4) qq902 qq903) qq901 :); (HeckeWeil.Money.refuteLe _ _ qq905 :)
     have qq910 := HeckeWeil.Money.payLeaf 39795454040000 819200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq911 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 409600000 (Real.log 1)) _ qq910
     have qq912 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27582215000436 1) _ qq911
     have qq913 := HeckeWeil.Money.payLeft _ _ _ qq606 _ (HeckeWeil.Money.payLeft _ _ _ qq677 _ qq912)
     have qq914 := HeckeWeil.Money.payScale 409600000 2 (qq678 + qq606 + qq618) (qq894 + qq606 + qq618) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq618 _ qq913)
     have qq915 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0))) _ (@HeckeWeil.Money.payLeft 409600000 qq602 _ qq603 qq42
       (@HeckeWeil.Money.payLeaf 409600000 409600000 qq42))
     have qq916 := HeckeWeil.Money.payRight _ _ _ qq894 _ (HeckeWeil.Money.payRight _ _ _ qq601 _ qq915)
     have qq917 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq914 (HeckeWeil.Money.payLeft _ _ _ qq618 _ qq916)
     have qq918 := HeckeWeil.Money.payRight _ _ _ qq621 _ (@HeckeWeil.Money.payRight 409600000 qq629 _ qq607 qq20 (HeckeWeil.Money.payLeaf 0 409600000 qq20))
     have qq919 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27582215000436 1 + (HeckeWeil.Money.scale 39795454040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 409600000 (Real.log 1))) _ qq918
     have qq920 := HeckeWeil.Money.payLeft _ _ _ qq618 _ (HeckeWeil.Money.payLeft _ _ _ qq606 _ qq919)
     have qq926 := fun (qq527 : qq363 = qq363 → 0 < qq363 → 0 < qq17) (qq528 : qq470 = qq460 → qq363 = qq363 → qq265 = qq46 → 0 < qq363 → qq16 ≤ qq265 → 0 < qq46)
       (qq529 : qq470 = qq460 → qq363 = qq363 → qq456 = qq460 → qq456 ≤ qq457 → 0 < qq363 → HeckeWeil.Money.scale 32 qq16 ≤ qq457)
       (qq530 : qq470 = qq460 → qq363 = qq363 → qq456 = qq460 → qq456 ≤ qq457 → 0 < qq363 → HeckeWeil.Money.scale 64 qq16 < qq457) (qq531 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → 0 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0) → 1 ≤ HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq532 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → qq47 ≤ qq33 → qq533 < qq534 → qq534 ≤ qq535 → qq47 = Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + qq48 → qq39 = qq536 → qq537 = qq538 → qq28 = qq539 → qq458 = qq39 → Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq48 → HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 15624 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 24 0) → Real.log (HeckeWeil.Money.NormLemma.qp 1023 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
       (HeckeWeil.Money.NormLemma.qp 15999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1023 0) → HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → Real.log 1 = 0 → Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → qq25 = qq466 → qq22 = qq467 → qq20 = qq468 → qq30 = qq469 → qq540 < qq20)
       (qq541 : qq368 = qq368 → qq370 = qq370 → qq19 < qq370 → qq388 < qq19 → qq19 < qq380) (qq542 : qq20 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq452 → qq447 ≤ HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + qq28 → qq540 < qq20 → qq533 < qq534 → qq534 ≤ qq535 → qq39 = qq536 → qq537 = qq538 → qq28 = qq539 → qq446 = qq448 → qq449 = qq451 → qq453 = qq454 → qq454 = qq455 → qq458 = qq39 → Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log (HeckeWeil.Money.NormLemma.qp 624 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1 → Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 24 0) → Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1023 0) → HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log 1 = 0 → qq462 = qq464 → qq463 = qq465 → qq25 = qq466 → qq22 = qq467 → qq20 = qq468 → qq30 = qq469 → qq543 < qq450)
       (qq544 : qq358 = qq358 → qq359 = qq359 → qq361 = qq361 → qq362 = qq362 → qq3 ≤ qq357 → 0 < qq357 → qq545 < qq362 → qq362 ≤ qq546) (qq547 : qq363 ≤ qq437) (qq548 : qq46 ≤ qq16) (qq549 : qq439 ≤ qq440) (qq550 : qq439 = qq442)
       (qq551 : qq443 = qq445) (qq552 : qq446 = qq448) (qq553 : qq449 = qq451) (qq554 : 0 < qq362) (qq555 : qq453 = qq454) (qq556 : qq454 = qq455) (qq557 : qq456 ≤ qq457) (qq558 : qq458 = qq39) (qq559 : qq16 ≤ qq265) (qq560 : qq265 = qq46)
       (qq561 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq48) (qq562 : 0 < qq45) (qq563 : HeckeWeil.Money.scale 4096
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq564 : HeckeWeil.Money.scale 19021 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (qq565 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq566 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       (qq567 : Real.log (HeckeWeil.Money.NormLemma.qp 624 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (qq568 : Real.log (HeckeWeil.Money.NormLemma.qp 15624 0) = HeckeWeil.Money.scale 1
       (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (qq569 : Real.log (HeckeWeil.Money.NormLemma.qp 1023 0) = HeckeWeil.Money.scale 10 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq570 : Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) (qq571 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq572 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) (qq573 : Real.log 1 = 0) (qq574 : qq457 ≤ qq459) (qq575 : qq3 ≤ qq357) (qq576 : qq19 < qq370) (qq577 : qq456 = qq460) (qq578 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq579 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq580 : qq441 = qq461) (qq581 : qq370 = qq370) (qq582 : qq368 = qq368) (qq583 : qq363 = qq363) (qq584 : qq362 = qq362) (qq585 : qq361 = qq361) (qq586 : qq444 = -qq440) (qq587 : qq359 = qq359) (qq588 : qq358 = qq358)
       (qq589 : qq462 = qq464) (qq590 : qq463 = qq465) (qq591 : qq25 = qq466) (qq592 : qq22 = qq467) (qq593 : qq20 = qq468) (qq594 : qq30 = qq469) (qq595 : qq470 = qq460) (qq596 : @LT.lt ℝ _ 0 1) =>
       have qq625 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq622 qq624 (HeckeWeil.Money.flipEq _ _ qq594) :); have qq633 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq628 (HeckeWeil.Money.payNeg _ _ _ _ qq632)
       (HeckeWeil.Money.weakenEq _ _ qq593) :); have qq643 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq618 _ qq636) qq642 (HeckeWeil.Money.weakenEq _ _ qq592) :); have qq644 := (HeckeWeil.Money.stepLL _ _ _ qq625
       (HeckeWeil.Money.stepLL _ _ _ qq633 qq643) :); have qq649 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq646 qq648 (HeckeWeil.Money.flipEq _ _ qq591) :); have qq659 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ qq618 _ qq653) qq658 (HeckeWeil.Money.weakenEq _ _ qq590) :); have qq663 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 10240000 _ _ qq463
       (@HeckeWeil.Money.payLeft 10240000 _ _ qq618 qq463 (@HeckeWeil.Money.payRight 10240000 qq654 _ qq657 qq463 (HeckeWeil.Money.payRight _ _ _ qq651 _ qq652)))) (HeckeWeil.Money.payRight _ _ _ qq662 _ qq660)
       (HeckeWeil.Money.flipEq _ _ qq589) :); have qq664 := (HeckeWeil.Money.stepLL _ _ _ qq649 (HeckeWeil.Money.stepLL _ _ _ qq659 qq663) :); have qq672 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq668 (HeckeWeil.Money.payNeg _ _ _ _ qq671)
       (HeckeWeil.Money.weakenEq _ _ qq586) :); have qq683 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq680 qq682 (HeckeWeil.Money.flipEq _ _ qq580) :); have qq691 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payZero 409600000 _) qq690 (HeckeWeil.Money.flipEq _ _ qq573) :); have qq692 := (HeckeWeil.Money.stepLL _ _ _ qq672 (HeckeWeil.Money.stepLL _ _ _ qq683 qq691) :);
       have qq706 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq704 (HeckeWeil.Money.payLeft _ _ _ qq698 _ qq705) (@HeckeWeil.Money.flipEq _ _ qq570) :); have qq720 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq719
       (@HeckeWeil.Money.payRight 204800000 qq698 _ qq713 _ (@HeckeWeil.Money.payRight 204800000 _ _ qq674 _ (@HeckeWeil.Money.payRight 204800000 _ _ qq697 _ qq702))) (@HeckeWeil.Money.flipEq _ _ qq569) :);
       have qq732 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq729 qq731 (@HeckeWeil.Money.flipEq _ _ qq568) :); have qq733 := (HeckeWeil.Money.stepLL _ _ _ qq706 (HeckeWeil.Money.stepLL _ _ _ qq720 qq732) :);
       have qq734 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq644 qq664) (HeckeWeil.Money.stepLL _ _ _ qq692 qq733) :); have qq750 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq747
       (HeckeWeil.Money.payRight _ _ _ qq740 _ qq749) (@HeckeWeil.Money.flipEq _ _ qq567) :); have qq763 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq754 qq762 (HeckeWeil.Money.flipEq _ _ qq558) :);
       have qq776 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq765 qq775 (HeckeWeil.Money.weakenEq _ _ qq551) :); have qq777 := (HeckeWeil.Money.stepLL _ _ _ qq750 (HeckeWeil.Money.stepLL _ _ _ qq763 qq776) :);
       have qq785 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq782 qq784 (HeckeWeil.Money.flipEq _ _ qq550) :); have qq812 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq805 qq811 qq572 :);
       have qq824 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq819 qq823 qq571 :); have qq837 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq831 qq836 qq564 :); have qq841 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq839
       (HeckeWeil.Money.payRight _ _ _ qq829 _ qq840) qq549 :); have qq842 := (HeckeWeil.Money.stepTL _ _ _ qq824 (HeckeWeil.Money.stepLL _ _ _ qq837 qq841) :); have qq925 := (fun (qq597 : 0 < qq363) =>
       have qq796 := (HeckeWeil.Money.DB.evenPos _ 6 (qq527 qq583 qq597) :); have qq797 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq21) qq796 :); have qq798 := (HeckeWeil.Money.DB.Same.pos
       (HeckeWeil.Money.DB.scaleSame 15999999 0 qq24) qq797 :); have qq799 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq798) :); have qq800 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq790 qq792) qq795 qq799 :); have qq813 := (HeckeWeil.Money.stepLT _ _ _ qq785 (HeckeWeil.Money.stepLT _ _ _ qq800 qq812) :); have qq856 := (HeckeWeil.Money.DB.evenPos _ 2 (qq527 qq583 qq597) :);
       have qq857 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq18) qq856 :); have qq871 := (HeckeWeil.Money.relax _ _ (qq528 qq595 qq583 qq560 qq597 qq559) :); have qq872 := (qq531 qq572
       (HeckeWeil.Money.protectCut _ qq870 qq871 qq562) :); have qq873 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.Bridge.dyadic _ _ _ qq864 2) qq596 qq872 :); have qq879 := (HeckeWeil.Money.protectCut _ qq878 (qq527 qq583 qq597) :); have qq880 := (HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 qq16) _
       (@HeckeWeil.Money.Bridge.dyadic _ qq16 qq33 (HeckeWeil.Money.Bridge.right qq16) 6) _ _ _ (HeckeWeil.Money.Bridge.right qq457) qq879 (qq530 qq595 qq583 qq577 qq557 qq597) :); have qq881 := (HeckeWeil.Money.Bridge.pay _
       (HeckeWeil.Money.scale 32 qq16) _ (@HeckeWeil.Money.Bridge.dyadic _ qq16 qq33 (HeckeWeil.Money.Bridge.right qq16) 5) _ _ _ (HeckeWeil.Money.Bridge.right qq457) qq879 (qq529 qq595 qq583 qq577 qq557 qq597) :);
       have qq882 := (HeckeWeil.Money.DB.mulLogP _ _ (qq528 qq595 qq583 qq560 qq597 qq559) :); have qq883 := (HeckeWeil.Money.DB.rpQ _ 1000000 999999 (HeckeWeil.Money.relax _ _ (qq527 qq583 qq597)) :);
       have qq884 := (HeckeWeil.Money.DB.mulLogP _ _ (qq527 qq583 qq597) :); have qq885 := (qq532 qq873 (@HeckeWeil.Money.Bridge.cmpLe _ qq46 qq47 (HeckeWeil.Money.Bridge.right qq46) _ qq16 qq33 (HeckeWeil.Money.Bridge.right qq16)
       (qq528 qq595 qq583 qq560 qq597 qq559) qq548) qq880 (HeckeWeil.Money.DB.logPosLe _ _ qq881 qq574) qq882
       (HeckeWeil.Money.DB.mulLogP _ _ qq798) qq883 qq884 qq558 qq561 qq563 qq565 qq566 qq567 qq568 qq569 qq570 qq571 qq573 qq578 qq579 qq591 qq592 qq593 qq594 :); have qq886 := (qq541 qq582 qq581 qq576
       (HeckeWeil.Money.protectCut _ qq863 qq885 qq857) :); have qq887 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right qq19) _ qq380 _ (@HeckeWeil.Money.Bridge.dyadic _ qq367 qq452
       (@HeckeWeil.Money.Bridge.right qq367) 1) qq857 qq886 :); have qq888 := (qq542 qq887 (@HeckeWeil.Money.Bridge.cmpLe _ qq363 qq447 (@HeckeWeil.Money.Bridge.right qq363) _ qq437 _ (@HeckeWeil.Money.Bridge.dyadic _ qq17 qq28
       (@HeckeWeil.Money.Bridge.right qq17) 1) qq597 qq547) qq885 qq880 (HeckeWeil.Money.DB.logPosLe _ _ qq881 qq574)
       (HeckeWeil.Money.DB.mulLogP _ _ qq798) qq883 qq884 qq552 qq553 qq555 qq556 qq558 qq565 qq566 qq567 qq568 qq569 qq570 qq571 qq572 qq573 qq589 qq590 qq591 qq592 qq593 qq594 :); have qq889 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq852
       (HeckeWeil.Money.payRight _ _ _ qq848 _ qq855) qq888 :); have qq899 := (HeckeWeil.Money.DB.evenPos _ 30 (qq527 qq583 qq597) :); have qq900 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq356) qq899 :);
       have qq907 := (qq544 qq588 qq587 qq585 qq584 qq575 qq900 (HeckeWeil.Money.protectCut _ qq906 qq888 qq554) :); have qq908 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq362) _ qq546 _
       (@HeckeWeil.Money.Bridge.dyadic _ qq360 qq443 (@HeckeWeil.Money.Bridge.right qq360) 2) qq554 qq907 :); have qq909 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq848 _ qq855)
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq896 qq898) qq908 :); have qq921 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq917 qq920 qq885 :); have qq922 := (HeckeWeil.Money.stepTT _ _ _ qq889 (HeckeWeil.Money.stepLT _ _ _ qq909 qq921) :);
       have qq923 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq777 qq813) (HeckeWeil.Money.stepTT _ _ _ qq842 qq922) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq734 qq923) :) :);
       (HeckeWeil.Money.refuteLt _ _ qq925 :)
     have qq934 := fun (qq927 : qq363 = qq363) (qq928 : 0 < qq363) => have qq930 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ qq437 qq363 (@HeckeWeil.Money.payLeaf 0 1 qq363))
       (@HeckeWeil.Money.payPlus 1 _ _ _ qq17 qq17 (@HeckeWeil.Money.payLeft 1 qq437 _ _ qq17 (@HeckeWeil.Money.payLeaf 2 1 qq17)) (@HeckeWeil.Money.payLeft 1 _ _ _ qq17 (@HeckeWeil.Money.payLeaf 3 1 qq17)))
       (HeckeWeil.Money.weakenEq _ _ qq927) :); have qq933 := (fun (qq929 : qq17 ≤ 0) => have qq931 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ qq363 (@HeckeWeil.Money.payZero 1 _)
       (@HeckeWeil.Money.payRight 1 _ _ _ qq363 (@HeckeWeil.Money.payLeaf 0 1 qq363)) qq928) (@HeckeWeil.Money.payLe 2 _ _ _ qq17 _ (@HeckeWeil.Money.payLeft 2 qq437 _ _ qq17 (@HeckeWeil.Money.payLeaf 2 2 qq17))
       (@HeckeWeil.Money.payZero 2 _) qq929) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq930 qq931) :) :); (HeckeWeil.Money.refuteLe _ _ qq933 :)
     let qq941 := HeckeWeil.Money.scale 0 qq17
     let qq942 := HeckeWeil.Money.scale 1 qq363 + (HeckeWeil.Money.scale 200 qq46 + HeckeWeil.Money.scale 200 qq265)
     let qq943 := HeckeWeil.Money.scale 200 qq16 + qq941 + qq942
     let qq944 := HeckeWeil.Money.scale 200 qq16 + qq437
     have qq945 := HeckeWeil.Money.payScale 2 1 qq943 (qq944 + qq942) qq17 (@HeckeWeil.Money.payLeft 2 _ _ _ qq17 (@HeckeWeil.Money.payRight 2 _ qq437 _ qq17 (@HeckeWeil.Money.payLeaf 0 2 qq17)))
     have qq946 := HeckeWeil.Money.payScale 2 100 qq943 (HeckeWeil.Money.scale 400 qq16 + qq941 + qq942) qq16 (@HeckeWeil.Money.payLeft 200 _ _ qq942 qq16 (@HeckeWeil.Money.payLeft 200 _ _ qq941 qq16
       (@HeckeWeil.Money.payLeaf 200 200 qq16)))
     have qq948 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 400 qq16) _ (HeckeWeil.Money.payLeaf 0 1 qq17)
     have qq949 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq363 + (HeckeWeil.Money.scale 200 qq46 + HeckeWeil.Money.scale 200 qq265)) _ qq948
     have qq950 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 400 qq16) _ (HeckeWeil.Money.payLeaf 1 1 qq17)
     have qq951 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq363 + (HeckeWeil.Money.scale 200 qq46 + HeckeWeil.Money.scale 200 qq265)) _ qq950
     let qq953 := HeckeWeil.Money.scale 400 qq16 + qq437
     have qq954 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq46) _ (HeckeWeil.Money.payLeaf 0 200 qq265)
     have qq955 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq363) _ qq954
     have qq956 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq265) _ (HeckeWeil.Money.payLeaf 200 200 qq46)
     have qq957 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq363) _ qq956
     have qq960 := HeckeWeil.Money.payZero 1 (qq953 + (HeckeWeil.Money.scale 0 qq363 + (HeckeWeil.Money.scale 400 qq46 + HeckeWeil.Money.scale 0 qq265)))
     have qq961 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 400 qq46 + HeckeWeil.Money.scale 0 qq265) _ (HeckeWeil.Money.payLeaf 0 1 qq363)
     have qq967 := fun (qq935 : qq470 = qq460) (qq936 : qq363 = qq363) (qq937 : qq265 = qq46) (qq938 : 0 < qq363) (qq939 : qq16 ≤ qq265) => have qq947 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq945 qq946
       (HeckeWeil.Money.weakenEq _ _ qq935) :); have qq952 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ qq942 _ qq363 (@HeckeWeil.Money.payLeft 1 _ _ _ qq363 (@HeckeWeil.Money.payLeaf 0 1 qq363)))
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq949 qq951) (HeckeWeil.Money.weakenEq _ _ qq936) :); have qq958 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq953 _ qq955) (HeckeWeil.Money.payRight _ _ _ qq953 _ qq957)
       (HeckeWeil.Money.weakenEq _ _ qq937) :); have qq959 := (HeckeWeil.Money.stepLL _ _ _ qq947 (HeckeWeil.Money.stepLL _ _ _ qq952 qq958) :); have qq962 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq960
       (HeckeWeil.Money.payRight _ _ _ qq953 _ qq961) qq938 :); have qq963 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 200 qq944 qq953 _ qq16 (@HeckeWeil.Money.payLeft 200 _ _ qq437 qq16
       (@HeckeWeil.Money.payLeaf 200 200 qq16))) (@HeckeWeil.Money.payRight 200 _ qq942 qq944 qq265 (@HeckeWeil.Money.payRight 200 _ _ _ qq265 qq954)) qq939 :); have qq966 := (fun (qq940 : qq46 ≤ 0) =>
       have qq964 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 200 _ _ _ qq46 _ (@HeckeWeil.Money.payRight 200 _ _ qq953 qq46 (@HeckeWeil.Money.payRight 200 _ _ _ qq46 qq956)) (@HeckeWeil.Money.payZero 200 _) qq940) qq963 :);
       have qq965 := (HeckeWeil.Money.stepLT _ _ _ qq959 (HeckeWeil.Money.stepTL _ _ _ qq962 qq964) :); (HeckeWeil.Money.crash _ qq965 :) :); (HeckeWeil.Money.refuteLe _ _ qq966 :)
     let qq974 := HeckeWeil.Money.scale 5000 qq16
     let qq975 := qq974 + qq941
     let qq976 := HeckeWeil.Money.scale 50 qq457 + HeckeWeil.Money.scale 50 qq456
     let qq977 := HeckeWeil.Money.scale 17 qq363 + qq976
     let qq978 := qq975 + qq977
     let qq979 := HeckeWeil.Money.scale 34 qq17
     let qq980 := qq974 + qq979
     have qq981 := HeckeWeil.Money.payScale 34 1 qq978 (qq980 + qq977) qq17 (@HeckeWeil.Money.payLeft 34 _ _ _ qq17 (@HeckeWeil.Money.payRight 34 qq941 _ _ qq17 (@HeckeWeil.Money.payLeaf 0 34 qq17)))
     have qq982 := HeckeWeil.Money.payScale 34 100 qq978 (HeckeWeil.Money.scale 8400 qq16 + qq941 + qq977) qq16 (@HeckeWeil.Money.payLeft 3400 qq975 _ qq977 qq16 (@HeckeWeil.Money.payLeft 3400 qq974 _ qq941 qq16
       (@HeckeWeil.Money.payLeaf 5000 3400 qq16)))
     let qq984 := HeckeWeil.Money.scale 0 qq363 + qq976
     have qq985 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8400 qq16) _ (HeckeWeil.Money.payLeaf 0 17 qq17)
     have qq986 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8400 qq16) _ (HeckeWeil.Money.payLeaf 17 17 qq17)
     have qq987 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq984 _ qq985) (HeckeWeil.Money.payLeft _ _ _ qq984 _ qq986)
     let qq989 := HeckeWeil.Money.scale 3400 qq16 + qq979
     let qq990 := qq989 + qq984
     have qq991 := HeckeWeil.Money.payScale 50 100 qq990 (HeckeWeil.Money.scale 8400 qq16 + qq979 + qq984) qq16 (@HeckeWeil.Money.payLeft 5000 _ _ qq984 qq16 (@HeckeWeil.Money.payLeft 5000 _ _ qq979 qq16
       (@HeckeWeil.Money.payLeaf 3400 5000 qq16)))
     have qq992 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 50 qq457) _ (HeckeWeil.Money.payLeaf 50 50 qq456)
     have qq993 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq363) _ qq992
     have qq996 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 50 qq456) _ (HeckeWeil.Money.payLeaf 50 50 qq457)
     have qq997 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq363) _ qq996
     have qq999 := HeckeWeil.Money.payLeft _ _ _ qq979 _ (HeckeWeil.Money.payLeaf 3400 1600 qq16)
     have qq1000 := HeckeWeil.Money.payScale 50 32 qq990 (qq980 + qq984) qq16 (HeckeWeil.Money.payLeft _ _ _ qq984 _ qq999)
     have qq1002 := HeckeWeil.Money.payRight _ _ _ qq980 _ (@HeckeWeil.Money.payLeft 17 _ _ qq976 qq363 (@HeckeWeil.Money.payLeaf 0 17 qq363))
     have qq1007 := fun (qq968 : qq470 = qq460) (qq969 : qq363 = qq363) (qq970 : qq456 = qq460) (qq971 : qq456 ≤ qq457) (qq972 : 0 < qq363) => have qq983 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq981 qq982
       (HeckeWeil.Money.weakenEq _ _ qq968) :); have qq988 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 17 _ qq977 _ qq363 (@HeckeWeil.Money.payLeft 17 _ _ qq976 qq363 (@HeckeWeil.Money.payLeaf 0 17 qq363))) qq987
       (HeckeWeil.Money.weakenEq _ _ qq969) :); have qq994 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq991 (HeckeWeil.Money.payRight _ _ _ qq989 _ qq993) (HeckeWeil.Money.flipEq _ _ qq970) :); have qq995 := (HeckeWeil.Money.stepLL _ _ _ qq983
       (HeckeWeil.Money.stepLL _ _ _ qq988 qq994) :); have qq998 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq989 _ qq993) (HeckeWeil.Money.payRight _ _ _ qq989 _ qq997) qq971 :);
       have qq1003 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 17 _) qq1002 qq972 :); have qq1006 := (fun (qq973 : qq457 < HeckeWeil.Money.scale 32 qq16) => have qq1001 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ qq989 _ qq997) qq1000 qq973 :); have qq1004 := (HeckeWeil.Money.stepLT _ _ _ qq998 (HeckeWeil.Money.stepTT _ _ _ qq1001 qq1003) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepLT _ _ _ qq995 qq1004) :) :); (HeckeWeil.Money.refuteLt _ _ qq1006 :)
     let qq1014 := HeckeWeil.Money.scale 9 qq363 + qq976
     let qq1015 := qq975 + qq1014
     let qq1016 := HeckeWeil.Money.scale 18 qq17
     let qq1017 := qq974 + qq1016
     have qq1018 := HeckeWeil.Money.payScale 18 1 qq1015 (qq1017 + qq1014) qq17 (@HeckeWeil.Money.payLeft 18 qq975 _ _ qq17 (@HeckeWeil.Money.payRight 18 qq941 _ qq974 qq17 (@HeckeWeil.Money.payLeaf 0 18 qq17)))
     have qq1019 := HeckeWeil.Money.payScale 18 100 qq1015 (HeckeWeil.Money.scale 6800 qq16 + qq941 + qq1014) qq16 (@HeckeWeil.Money.payLeft 1800 qq975 _ qq1014 qq16 (@HeckeWeil.Money.payLeft 1800 qq974 _ qq941 qq16
       (@HeckeWeil.Money.payLeaf 5000 1800 qq16)))
     have qq1021 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6800 qq16) _ (HeckeWeil.Money.payLeaf 0 9 qq17)
     have qq1022 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6800 qq16) _ (HeckeWeil.Money.payLeaf 9 9 qq17)
     have qq1023 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq984 _ qq1021) (HeckeWeil.Money.payLeft _ _ _ qq984 _ qq1022)
     let qq1025 := HeckeWeil.Money.scale 1800 qq16 + qq1016
     let qq1026 := qq1025 + qq984
     have qq1027 := HeckeWeil.Money.payScale 50 100 qq1026 (HeckeWeil.Money.scale 6800 qq16 + qq1016 + qq984) qq16 (@HeckeWeil.Money.payLeft 5000 _ _ qq984 qq16 (@HeckeWeil.Money.payLeft 5000 _ _ qq1016 qq16
       (@HeckeWeil.Money.payLeaf 1800 5000 qq16)))
     have qq1030 := HeckeWeil.Money.payLeft _ _ _ qq1016 _ (HeckeWeil.Money.payLeaf 1800 3200 qq16)
     have qq1031 := HeckeWeil.Money.payScale 50 64 qq1026 (qq1017 + qq984) qq16 (HeckeWeil.Money.payLeft _ _ _ qq984 _ qq1030)
     have qq1033 := HeckeWeil.Money.payRight _ _ _ qq1017 _ (@HeckeWeil.Money.payLeft 9 _ _ qq976 qq363 (@HeckeWeil.Money.payLeaf 0 9 qq363))
     have qq1038 := fun (qq1008 : qq470 = qq460) (qq1009 : qq363 = qq363) (qq1010 : qq456 = qq460) (qq1011 : qq456 ≤ qq457) (qq1012 : 0 < qq363) => have qq1020 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1018 qq1019
       (HeckeWeil.Money.weakenEq _ _ qq1008) :); have qq1024 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 9 qq984 qq1014 _ qq363 (@HeckeWeil.Money.payLeft 9 _ _ qq976 qq363 (@HeckeWeil.Money.payLeaf 0 9 qq363))) qq1023
       (HeckeWeil.Money.weakenEq _ _ qq1009) :); have qq1028 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1027 (@HeckeWeil.Money.payRight 50 qq984 _ qq1025 qq456 qq993) (HeckeWeil.Money.flipEq _ _ qq1010) :);
       have qq1029 := (HeckeWeil.Money.stepLL _ _ _ qq1020 (HeckeWeil.Money.stepLL _ _ _ qq1024 qq1028) :); have qq1034 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 9 _) qq1033 qq1012 :); have qq1037 := (fun
       (qq1013 : qq457 ≤ HeckeWeil.Money.scale 64 qq16) => have qq1032 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 50 qq984 _ qq1025 qq457 qq997) qq1031 qq1013 :); have qq1035 := (HeckeWeil.Money.stepLT _ _ _
       (@HeckeWeil.Money.payLe 50 _ qq1026 _ qq456 qq457 (@HeckeWeil.Money.payRight 50 qq984 _ qq1025 qq456 qq993) (@HeckeWeil.Money.payRight 50 qq984 _ qq1025 qq457 qq997) qq1011) (HeckeWeil.Money.stepLT _ _ _ qq1032 qq1034) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq1029 qq1035) :) :); (HeckeWeil.Money.refuteLe _ _ qq1037 :)
     have qq1043 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 6931 1)
     have qq1048 := fun (qq1039 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq1040 : 0 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) =>
       have qq1042 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 6931 _ _ _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6931 _))) (@HeckeWeil.Money.payScale 1 10000 _ _ _
       (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 27724 10000 _))) qq1039 :); have qq1047 := (fun (qq1041 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
       have qq1044 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 4 _ _ _ (@HeckeWeil.Money.payRight 27724 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 27724 _))) qq1043 qq1041 :);
       have qq1045 := (HeckeWeil.Money.stepTL _ _ _ qq1044 (@HeckeWeil.Money.payLe 17724 _ _ _ _ _ (@HeckeWeil.Money.payZero 17724 _) (@HeckeWeil.Money.payRight 17724 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 17724 _)) qq1040) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ qq1042 qq1045) :) :); (HeckeWeil.Money.refuteLt _ _ qq1047 :)
     let qq1075 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 qq22
     let qq1076 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 qq39
     let qq1077 := qq1075 + (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 qq25 + qq1076)
     have qq1078 := HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 qq30
     let qq1079 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 qq20
     have qq1080 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq1079 _ qq1078)
     let qq1081 := HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828861000000 qq33
     let qq1082 := HeckeWeil.Money.scale 102400307199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999942972168759113 qq28
     let qq1083 := HeckeWeil.Money.scale 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828794828861 (Real.log 1) + (qq1081 + qq1082)
     let qq1084 := HeckeWeil.Money.scale 45717531362650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680351430124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999602973166000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1083
     have qq1085 := HeckeWeil.Money.payRight _ _ _ qq1084 _ (HeckeWeil.Money.payLeft _ _ _ qq1077 _ qq1080)
     let qq1086 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 qq42 + HeckeWeil.Money.scale 4571753136265 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))
     let qq1087 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0)) + qq1086
     let qq1088 := HeckeWeil.Money.scale 4571753136265 qq47
     let qq1089 := HeckeWeil.Money.scale 4571753136265 qq48 + HeckeWeil.Money.scale 4571753136265 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let qq1090 := qq1088 + qq1089
     let qq1091 := HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828861000000 qq534
     let qq1092 := HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828861000000 qq535
     let qq1093 := qq1092 + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
     let qq1094 := qq1091 + qq1093
     let qq1095 := qq1094 + (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 102400153599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999936114638311424 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let qq1096 := qq1087 + qq1090 + qq1095
     have qq1097 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828794828861 (Real.log 1)) _
       (@HeckeWeil.Money.payRight 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 qq1082 _ qq1081 qq28
       (@HeckeWeil.Money.payLeaf 102400307199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999942972168759113 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 qq28))
     have qq1098 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45717531362650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680351430124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999602973166000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq1097
     let qq1099 := HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (qq54 + qq1079) + qq1077
     have qq1100 := HeckeWeil.Money.payLeft _ _ _ qq1096 _ (HeckeWeil.Money.payLeft _ _ _ qq1099 _ qq1098)
     let qq1101 := HeckeWeil.Money.scale 45717531362650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680351430124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999602973166000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828794828861
       (Real.log 1) + (qq1081 + HeckeWeil.Money.scale 102400511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999952115542689365 qq28))
     have qq1102 := HeckeWeil.Money.payScale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 2 (qq1084 + qq1099 + qq1096) (qq1101 + qq1099 + qq1096) qq28 qq1100
     have qq1104 := HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 qq20
     let qq1105 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 qq30
     have qq1106 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
       (HeckeWeil.Money.payRight _ _ _ qq1105 _ qq1104)
     have qq1107 := HeckeWeil.Money.payRight _ _ _ qq1101 _ (HeckeWeil.Money.payLeft _ _ _ qq1077 _ qq1106)
     have qq1109 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828794828861 (Real.log 1)) _
       (@HeckeWeil.Money.payRight 307200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013715060895378 _ _ qq1081 qq28
       (@HeckeWeil.Money.payLeaf 102400204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999938400481793987 307200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013715060895378 qq28))
     have qq1110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45717531362650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680351430124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999602973166000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq1109
     let qq1111 := qq1105 + HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 qq20
     let qq1112 := HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq1111
     let qq1113 := qq1112 + qq1077
     have qq1114 := HeckeWeil.Money.payLeft _ _ _ qq1096 _ (HeckeWeil.Money.payLeft _ _ _ qq1113 _ qq1110)
     let qq1115 := qq1081 + HeckeWeil.Money.scale 102400204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999938400481793987 qq28
     let qq1116 := HeckeWeil.Money.scale 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828794828861 (Real.log 1) + qq1115
     let qq1117 := HeckeWeil.Money.scale 45717531362650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680351430124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999602973166000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1116
     have qq1118 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 6 (qq1117 + qq1113 + qq1096) (qq1101 + qq1113 + qq1096) qq28 qq1114
     have qq1119 := HeckeWeil.Money.payRight _ _ _ qq1117 _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 qq1077 _ qq1112 qq22
       (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 qq1075 _ _ qq22
       (@HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 qq22)))
     have qq1122 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 qq22) _
       (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 qq81 _ qq1076 qq25
       (@HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 qq25))
     have qq1123 := HeckeWeil.Money.payRight _ _ _ qq1117 _ (HeckeWeil.Money.payRight _ _ _ qq1112 _ qq1122)
     have qq1124 := HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 qq22
     have qq1125 := HeckeWeil.Money.payLeft _ _ _ (qq81 + qq1076) _ qq1124
     have qq1126 := HeckeWeil.Money.payRight _ _ _ qq1117 _ (HeckeWeil.Money.payRight _ _ _ qq1112 _ qq1125)
     have qq1127 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq1096 _ qq1126)
     let qq1129 := qq1075 + (qq81 + qq1076)
     let qq1130 := qq1112 + qq1129
     have qq1131 := HeckeWeil.Money.payLeaf 0 45717531362650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have qq1132 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680351430124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999602973166000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1131
     have qq1133 := HeckeWeil.Money.payLeft _ _ _ qq1130 _ (HeckeWeil.Money.payLeft _ _ _ qq1116 _ qq1132)
     let qq1134 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680351430124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999602973166000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1116 + qq1130
     let qq1135 := qq1134 + qq1096
     have qq1136 := HeckeWeil.Money.payScale 4571753136265 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq1135 (qq1117 + qq1130 + qq1096) 1
       (HeckeWeil.Money.payLeft _ _ _ qq1096 _ qq1133)
     have qq1137 := HeckeWeil.Money.payLeaf 4571753136265 4571753136265 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have qq1138 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 680351430124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999602973166000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1137
     have qq1139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq1138
     have qq1140 := HeckeWeil.Money.payLeft _ _ _ qq1130 _ (HeckeWeil.Money.payLeft _ _ _ qq1116 _ qq1139)
     have qq1141 := HeckeWeil.Money.payScale 4571753136265 1 qq1135 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 9143506272530
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680351430124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999602973166000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1116 + qq1130 + qq1096) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (HeckeWeil.Money.payLeft _ _ _ qq1096 _ qq1140)
     have qq1143 := HeckeWeil.Money.payRight _ _ _ qq1087 _ (@HeckeWeil.Money.payRight 4571753136265 qq1089 _ qq1088 _ (@HeckeWeil.Money.payRight 4571753136265 _ _ _ _ (@HeckeWeil.Money.payLeaf 4571753136265 4571753136265 _)))
     have qq1144 := HeckeWeil.Money.payRight _ _ _ qq1134 _ (HeckeWeil.Money.payLeft _ _ _ qq1095 _ qq1143)
     have qq1147 := HeckeWeil.Money.payLeaf 4571753136265 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257041692596 (Real.log 1)
     have qq1148 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680351430124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999602973166000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq1115 _ qq1147)
     let qq1149 := qq1088 + (HeckeWeil.Money.scale 4571753136265 qq48 + HeckeWeil.Money.scale 9143506272530 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
     have qq1150 := HeckeWeil.Money.payLeft _ _ _ (qq1087 + qq1149 + qq1095) _ (HeckeWeil.Money.payLeft _ _ _ qq1130 _ qq1148)
     have qq1152 := HeckeWeil.Money.payLeft _ _ _ qq1095 _ (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ qq1087 qq1149 _
       (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ _ qq1086 _
       (@HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _)))
     let qq1153 := HeckeWeil.Money.scale 4571753136265 (Real.log 1) + qq1115
     let qq1154 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680351430124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999602973166000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1153 + qq1130
     have qq1155 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 102400153599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999936114638311424 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 qq1093 _ qq1091 _
       (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ _ qq1092 _
       (@HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _)))
     let qq1156 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0)) + qq1086 + qq1149
     have qq1157 := HeckeWeil.Money.payRight _ _ _ qq1154 _ (HeckeWeil.Money.payRight _ _ _ qq1156 _ qq1155)
     let qq1158 := qq1156 + qq1095
     let qq1159 := qq1091 + (qq1092 + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))
     let qq1160 := qq1156 + (qq1159 + (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 102400153599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999936114638311424 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq1161 := qq1154 + qq1160
     have qq1162 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 1 (qq1154 + qq1158) qq1161 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) qq1157
     have qq1163 := HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563
       (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))
     have qq1164 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq1163
     have qq1165 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 102400153599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999936114638311424 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1164
     have qq1166 := HeckeWeil.Money.payRight _ _ _ qq1156 _ (HeckeWeil.Money.payRight _ _ _ qq1159 _ qq1165)
     have qq1167 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1162 (HeckeWeil.Money.payRight _ _ _ qq1154 _ qq1166)
     have qq1169 := HeckeWeil.Money.payLeaf 680351430124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999602973166000000 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022858434825630
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1170 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571753136265 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1169
     have qq1171 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq1170
     have qq1172 := HeckeWeil.Money.payLeft _ _ _ qq1130 _ (HeckeWeil.Money.payLeft _ _ _ qq1153 _ qq1171)
     have qq1173 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 10 qq1161 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680351942124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999625831600825630
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1153 + qq1130 + qq1160) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1160 _ qq1172)
     have qq1174 := HeckeWeil.Money.payLeaf 4571753136265 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log 1)
     have qq1175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680351942124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999625831600825630
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq1115 _ qq1174)
     have qq1176 := HeckeWeil.Money.payLeft _ _ _ qq1160 _ (HeckeWeil.Money.payLeft _ _ _ qq1130 _ qq1175)
     have qq1177 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1173 qq1176
     have qq1180 := HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563
       (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))
     have qq1181 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq1180
     have qq1182 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 102400153599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999936114638311424 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1181
     have qq1183 := HeckeWeil.Money.payRight _ _ _ qq1156 _ (HeckeWeil.Money.payRight _ _ _ qq1094 _ qq1182)
     let qq1184 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680351942124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999625831600825630
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006857596618828 (Real.log 1) + qq1115) + qq1130
     have qq1185 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 1 (qq1184 + qq1158)
       (qq1184 + (qq1156 + (qq1094 + (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 102400153599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999936114638311424 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))
       (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) (HeckeWeil.Money.payRight _ _ _ qq1184 _ qq1183)
     have qq1186 := HeckeWeil.Money.payLeaf 102400153599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999936114638311424 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq1187 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1186
     have qq1188 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq1187
     have qq1189 := HeckeWeil.Money.payRight _ _ _ qq1156 _ (HeckeWeil.Money.payRight _ _ _ qq1094 _ qq1188)
     have qq1190 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1185 (HeckeWeil.Money.payRight _ _ _ qq1184 _ qq1189)
     have qq1192 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 102400204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999938400481793987 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1181
     have qq1193 := HeckeWeil.Money.payRight _ _ _ qq1156 _ (HeckeWeil.Money.payRight _ _ _ qq1094 _ qq1192)
     have qq1194 := HeckeWeil.Money.payLeaf 102400204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999938400481793987 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq1195 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1194
     have qq1196 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq1195
     have qq1197 := HeckeWeil.Money.payRight _ _ _ qq1156 _ (HeckeWeil.Money.payRight _ _ _ qq1094 _ qq1196)
     let qq1198 := qq1156 + (qq1094 + (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 102400307199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999942972168759113 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq1199 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 2
       (qq1184 + (qq1156 + (qq1094 + (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 102400204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999938400481793987 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))
       (qq1184 + qq1198) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq1184 _ qq1197)
     have qq1200 := HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006857596618828 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563
       (Real.log 1)
     have qq1201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680351942124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999625831600825630
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq1115 _ qq1200)
     have qq1202 := HeckeWeil.Money.payLeft _ _ _ qq1198 _ (HeckeWeil.Money.payLeft _ _ _ qq1130 _ qq1201)
     have qq1203 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1199 qq1202
     let qq1205 := HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143440101391 (Real.log 1) + qq1115
     let qq1206 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680351942124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999625831600825630
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1205
     have qq1207 := HeckeWeil.Money.payRight _ _ _ qq1206 _ (@HeckeWeil.Money.payLeft 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 _ qq1112 qq1129 _
       (@HeckeWeil.Money.payLeft 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 _ _ qq1111 _
       (@HeckeWeil.Money.payLeaf 0 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 _)))
     have qq1208 := HeckeWeil.Money.payLeaf 102400307199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999942972168759113 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq1209 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1208
     have qq1210 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq1209
     have qq1211 := HeckeWeil.Money.payRight _ _ _ qq1156 _ (HeckeWeil.Money.payRight _ _ _ qq1094 _ qq1210)
     let qq1212 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq1111
     let qq1213 := qq1212 + qq1129
     let qq1214 := qq1206 + qq1213
     let qq1215 := qq1094 + (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 204800307199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999872229276622848 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let qq1216 := qq1156 + qq1215
     let qq1217 := qq1214 + qq1216
     have qq1218 := HeckeWeil.Money.payScale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 1 (qq1214 + qq1198) qq1217 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
       (HeckeWeil.Money.payRight _ _ _ qq1214 _ qq1211)
     have qq1219 := HeckeWeil.Money.payLeaf 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735
       (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have qq1220 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800307199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999872229276622848 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq1219
     have qq1221 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq1220
     have qq1222 := HeckeWeil.Money.payRight _ _ _ qq1156 _ (HeckeWeil.Money.payRight _ _ _ qq1094 _ qq1221)
     have qq1223 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1218 (HeckeWeil.Money.payRight _ _ _ qq1214 _ qq1222)
     have qq1225 := HeckeWeil.Money.payLeaf 680351942124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999625831600825630 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999858514215727470
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1226 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571753136265 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1225
     have qq1227 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq1226
     have qq1228 := HeckeWeil.Money.payLeft _ _ _ qq1213 _ (HeckeWeil.Money.payLeft _ _ _ qq1205 _ qq1227)
     have qq1229 := HeckeWeil.Money.payScale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 2 qq1217 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 885151942124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999484345816553100
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1205 + qq1213 + qq1216) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1216 _ qq1228)
     have qq1230 := HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143440101391 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735
       (Real.log 1)
     have qq1231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 885151942124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999484345816553100
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq1115 _ qq1230)
     have qq1232 := HeckeWeil.Money.payLeft _ _ _ qq1216 _ (HeckeWeil.Money.payLeft _ _ _ qq1213 _ qq1231)
     have qq1233 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1229 qq1232
     have qq1237 := HeckeWeil.Money.payLeaf 0 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 qq42
     have qq1238 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4571753136265 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq1237
     have qq1239 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0))) _ qq1238
     have qq1240 := HeckeWeil.Money.payLeft _ _ _ qq1215 _ (HeckeWeil.Money.payLeft _ _ _ qq1149 _ qq1239)
     let qq1241 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 885151942124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999484345816553100
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999938400547965126 (Real.log 1) + qq1115)
     let qq1242 := qq1241 + qq1213
     let qq1243 := qq203 + HeckeWeil.Money.scale 4571753136265 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let qq1244 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0)) + qq1243 + qq1149
     let qq1245 := qq1244 + qq1215
     have qq1246 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 2 (qq1242 + qq1245) (qq1242 + qq1216) qq42
       (HeckeWeil.Money.payRight _ _ _ qq1242 _ qq1240)
     have qq1247 := HeckeWeil.Money.payRight _ _ _ qq1212 _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ _ qq1075 qq39
       (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 qq1076 _ qq81 qq39
       (@HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 qq39)))
     have qq1248 := HeckeWeil.Money.payLeft _ _ _ qq1245 _ (HeckeWeil.Money.payRight _ _ _ qq1241 _ qq1247)
     have qq1250 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999938400547965126 (Real.log 1)) _
       (@HeckeWeil.Money.payRight 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 _ _ qq1081 qq28
       (@HeckeWeil.Money.payLeaf 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 qq28))
     have qq1251 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 885151942124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999484345816553100
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq1250
     let qq1252 := qq1075 + (qq81 + HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 qq39)
     have qq1253 := HeckeWeil.Money.payLeft _ _ _ (qq1212 + qq1252) _ qq1251
     have qq1254 := HeckeWeil.Money.payLeaf 0 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have qq1255 := HeckeWeil.Money.payLeft _ _ _ qq1252 _ (HeckeWeil.Money.payLeft _ _ _ qq1111 _ qq1254)
     let qq1256 := HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 qq28
     have qq1257 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 885151942124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999484345816553100
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999938400547965126 (Real.log 1) + (qq1081 + qq1256))) _ qq1255
     have qq1258 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999938400547965126 (Real.log 1)) _
       (@HeckeWeil.Money.payLeft 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 qq1081 _ qq1256 qq33
       (@HeckeWeil.Money.payLeaf 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828861000000 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 qq33))
     have qq1259 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 885151942124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999484345816553100
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq1258
     let qq1260 := qq1112 + qq1252
     have qq1261 := HeckeWeil.Money.payLeft _ _ _ qq1245 _ (HeckeWeil.Money.payLeft _ _ _ qq1260 _ qq1259)
     have qq1262 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq1245 _ qq1257) qq1261
     have qq1264 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 204800307199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999872229276622848 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@HeckeWeil.Money.payRight 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828861000000 _ qq1093 qq1091 qq535
       (@HeckeWeil.Money.payLeft 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828861000000 _ qq1092 _ qq535
       (@HeckeWeil.Money.payLeaf 0 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828861000000 qq535)))
     let qq1265 := HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999863085968863735 qq33
     let qq1266 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 885151942124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999484345816553100
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999938400547965126 (Real.log 1) + (qq1265 + qq1256)) + qq1260
     have qq1267 := HeckeWeil.Money.payRight _ _ _ qq1266 _ (HeckeWeil.Money.payRight _ _ _ qq1244 _ qq1264)
     let qq1268 := HeckeWeil.Money.scale 0 qq535
     let qq1269 := qq1091 + (qq1268 + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))
     let qq1270 := qq1269 + (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 204800307199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999872229276622848 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let qq1271 := qq1244 + qq1270
     let qq1272 := qq1266 + qq1271
     have qq1273 := HeckeWeil.Money.payScale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828861 1000000 qq1272 (qq1266 + qq1245) qq535 qq1267
     have qq1274 := HeckeWeil.Money.payLeaf 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828794828861 qq28
     have qq1275 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999938400547965126 (Real.log 1)) _
       (HeckeWeil.Money.payRight _ _ _ qq1265 _ qq1274)
     have qq1276 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 885151942124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999484345816553100
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq1275
     have qq1277 := HeckeWeil.Money.payLeft _ _ _ qq1271 _ (HeckeWeil.Money.payLeft _ _ _ qq1260 _ qq1276)
     let qq1278 := HeckeWeil.Money.scale 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999938400547965126 (Real.log 1) + (qq1265 + qq1082)
     let qq1279 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 885151942124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999484345816553100
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1278
     have qq1280 := HeckeWeil.Money.payScale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828861 1000001 qq1272 (qq1279 + qq1260 + qq1271) qq28 qq1277
     have qq1283 := HeckeWeil.Money.payRight _ _ _ qq1112 _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ _ qq1075 qq39
       (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 qq1076 _ qq81 qq39
       (@HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 qq39)))
     have qq1284 := HeckeWeil.Money.payLeft _ _ _ qq1271 _ (HeckeWeil.Money.payRight _ _ _ qq1279 _ qq1283)
     have qq1285 := HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0))
     have qq1286 := HeckeWeil.Money.payLeft _ _ _ qq1149 _ (HeckeWeil.Money.payLeft _ _ _ qq1243 _ qq1285)
     have qq1287 := HeckeWeil.Money.payRight _ _ _ (qq1279 + qq1130) _ (HeckeWeil.Money.payLeft _ _ _ qq1270 _ qq1286)
     have qq1288 := HeckeWeil.Money.payRight _ _ _ qq1112 _ (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 _ _ qq1075 qq25
       (@HeckeWeil.Money.payLeft 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 qq81 _ qq1076 qq25
       (@HeckeWeil.Money.payLeaf 0 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 qq25)))
     let qq1289 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0)) + qq1243
     have qq1290 := HeckeWeil.Money.payLeft _ _ _ (qq1289 + qq1149 + qq1270) _ (HeckeWeil.Money.payRight _ _ _ qq1279 _ qq1288)
     have qq1291 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1287 qq1290
     let qq1293 := HeckeWeil.Money.scale 0 qq48 + HeckeWeil.Money.scale 9143506272530 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq1294 := HeckeWeil.Money.payLeaf 0 4571753136265 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq1295 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0))) _
       (HeckeWeil.Money.payRight _ _ _ qq203 _ qq1294)
     have qq1296 := HeckeWeil.Money.payLeft _ _ _ (qq1088 + qq1293) _ qq1295
     let qq1297 := qq1279 + qq1113
     have qq1298 := HeckeWeil.Money.payRight _ _ _ qq1297 _ (HeckeWeil.Money.payLeft _ _ _ qq1270 _ qq1296)
     have qq1299 := HeckeWeil.Money.payRight _ _ _ qq1289 _ (@HeckeWeil.Money.payRight 4571753136265 qq1293 _ qq1088 qq48 (@HeckeWeil.Money.payLeft 4571753136265 _ _ _ qq48 (@HeckeWeil.Money.payLeaf 0 4571753136265 qq48)))
     have qq1300 := HeckeWeil.Money.payRight _ _ _ qq1297 _ (HeckeWeil.Money.payLeft _ _ _ qq1270 _ qq1299)
     have qq1301 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1298 qq1300
     let qq1302 := HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0)) + (qq203 + HeckeWeil.Money.scale 0
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
     have qq1303 := HeckeWeil.Money.payRight _ _ _ qq1302 _ (@HeckeWeil.Money.payLeft 4571753136265 qq1088 _ qq1293 qq47 (@HeckeWeil.Money.payLeaf 4571753136265 4571753136265 qq47))
     have qq1304 := HeckeWeil.Money.payRight _ _ _ qq1297 _ (HeckeWeil.Money.payLeft _ _ _ qq1270 _ qq1303)
     have qq1306 := HeckeWeil.Money.payLeaf 102400153599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999936114638311424 102400153599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999936114638311424
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq1307 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1306
     have qq1308 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq1307
     let qq1309 := HeckeWeil.Money.scale 9143506272530 qq47
     let qq1310 := qq1302 + (qq1309 + qq1293)
     have qq1311 := HeckeWeil.Money.payRight _ _ _ qq1310 _ (HeckeWeil.Money.payRight _ _ _ qq1269 _ qq1308)
     let qq1312 := qq1269 + (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 102400153599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999936114638311424 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let qq1313 := qq1310 + qq1312
     let qq1314 := qq1297 + qq1313
     have qq1315 := HeckeWeil.Money.payScale 25000037499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999984402987869 4096 qq1314 (qq1297 + (qq1310 + qq1270)) (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq1297 _ qq1311)
     have qq1316 := HeckeWeil.Money.payLeaf 885151942124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999484345816553100 475550713324999999999999999999999999999999999999999999999999999999999999999999999999999999999999999703313635244118
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571753136265 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1316
     have qq1318 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq1317
     have qq1319 := HeckeWeil.Money.payLeft _ _ _ qq1113 _ (HeckeWeil.Money.payLeft _ _ _ qq1278 _ qq1318)
     let qq1320 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1360702655449999999999999999999999999999999999999999999999999999999999999999999999999999999999999999187659451797218
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1278 + qq1113
     have qq1321 := HeckeWeil.Money.payScale 25000037499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999984402987869 19022 qq1314 (qq1320 + qq1313) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ qq1313 _ qq1319)
     have qq1324 := HeckeWeil.Money.payRight _ _ _ qq1302 _ (@HeckeWeil.Money.payRight 4571753136265 _ qq1293 qq1309 _ (@HeckeWeil.Money.payRight 4571753136265 _ _ _ _ (@HeckeWeil.Money.payLeaf 4571753136265 4571753136265 _)))
     have qq1325 := HeckeWeil.Money.payRight _ _ _ qq1320 _ (HeckeWeil.Money.payLeft _ _ _ qq1312 _ qq1324)
     have qq1326 := HeckeWeil.Money.payRight _ _ _ qq1302 _ (@HeckeWeil.Money.payRight 4571753136265 _ qq1089 qq1309 qq48 (@HeckeWeil.Money.payLeft 4571753136265 _ _ _ qq48 (@HeckeWeil.Money.payLeaf 0 4571753136265 qq48)))
     have qq1327 := HeckeWeil.Money.payRight _ _ _ qq1320 _ (HeckeWeil.Money.payLeft _ _ _ qq1312 _ qq1326)
     let qq1329 := qq1302 + (qq1309 + qq1089)
     have qq1330 := HeckeWeil.Money.payLeaf 0 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828861000000 qq534
     have qq1331 := HeckeWeil.Money.payLeft _ _ _ (qq1268 + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0))) _ qq1330
     have qq1332 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 102400153599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999936114638311424 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq1331
     have qq1333 := HeckeWeil.Money.payRight _ _ _ qq1320 _ (HeckeWeil.Money.payRight _ _ _ qq1329 _ qq1332)
     have qq1334 := HeckeWeil.Money.payLeaf 0 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828861000000 qq535
     have qq1335 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ qq1334
     have qq1336 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq534) _ qq1335
     have qq1337 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 102400153599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999936114638311424 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq1336
     have qq1338 := HeckeWeil.Money.payRight _ _ _ qq1320 _ (HeckeWeil.Money.payRight _ _ _ qq1329 _ qq1337)
     let qq1340 := HeckeWeil.Money.scale 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999938400547965126
       (Real.log 1) + (HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 qq33 + qq1082)
     have qq1341 := HeckeWeil.Money.payLeaf 746302655449999999999999999999999999999999999999999999999999999999999999999999999999999999999999999584686285797218 614399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999602973166000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1342 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571753136265 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1341
     have qq1343 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq1342
     have qq1344 := HeckeWeil.Money.payLeft _ _ _ qq1113 _ (HeckeWeil.Money.payLeft _ _ _ qq1340 _ qq1343)
     let qq1345 := qq1329 + (HeckeWeil.Money.scale 0 qq534 + qq1093 + (HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 102400153599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999936114638311424 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq1346 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 746302655449999999999999999999999999999999999999999999999999999999999999999999999999999999999999999584686285797218
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1340 + qq1113
     have qq1347 := HeckeWeil.Money.payScale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828861000000 6 (qq1346 + qq1345)
       (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1360702655449999999999999999999999999999999999999999999999999999999999999999999999999999999999999999187659451797218
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1340 + qq1113 + qq1345) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1345 _ qq1344)
     have qq1348 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999938400547965126 (Real.log 1)) _
       (@HeckeWeil.Money.payLeft 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828861000000 _ qq1265 qq1082 qq33
       (@HeckeWeil.Money.payLeaf 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828861000000 qq33))
     have qq1349 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1360702655449999999999999999999999999999999999999999999999999999999999999999999999999999999999999999187659451797218
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq1348
     have qq1350 := HeckeWeil.Money.payLeft _ _ _ qq1345 _ (HeckeWeil.Money.payLeft _ _ _ qq1113 _ qq1349)
     have qq1351 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1347 qq1350
     have qq1352 := HeckeWeil.Money.payRight _ _ _ qq1346 _ (@HeckeWeil.Money.payRight 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828861000000 _ qq1095 qq1329 qq534
       (@HeckeWeil.Money.payLeft 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828861000000 _ qq1094 _ qq534
       (@HeckeWeil.Money.payLeft 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828861000000 _ qq1091 qq1093 qq534 qq1330)))
     have qq1355 := HeckeWeil.Money.payLeft _ _ _ qq1095 _ (@HeckeWeil.Money.payRight 4571753136265 qq1090 _ qq1302 qq47 (@HeckeWeil.Money.payLeft 4571753136265 qq1088 qq1309 qq1089 qq47
       (@HeckeWeil.Money.payLeaf 4571753136265 4571753136265 qq47)))
     have qq1356 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999938400547965126 (Real.log 1)) _
       (@HeckeWeil.Money.payLeft 4571753136265 _ qq1081 qq1082 qq33 (@HeckeWeil.Money.payLeaf 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 4571753136265 qq33))
     have qq1357 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 746302655449999999999999999999999999999999999999999999999999999999999999999999999999999999999999999584686285797218
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq1356
     let qq1358 := qq1302 + qq1090 + qq1095
     have qq1359 := HeckeWeil.Money.payLeft _ _ _ qq1358 _ (HeckeWeil.Money.payLeft _ _ _ qq1113 _ qq1357)
     have qq1361 := HeckeWeil.Money.payLeaf 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933828794828861 4571753136265 (Real.log 1)
     have qq1362 := HeckeWeil.Money.payLeft _ _ _ (qq1081 + qq1082) _ qq1361
     have qq1363 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 746302655449999999999999999999999999999999999999999999999999999999999999999999999999999999999999999584686285797218
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq1362
     have qq1364 := HeckeWeil.Money.payLeft _ _ _ qq1358 _ (HeckeWeil.Money.payLeft _ _ _ qq1113 _ qq1363)
     have qq1365 := HeckeWeil.Money.payLeaf 746302655449999999999999999999999999999999999999999999999999999999999999999999999999999999999999999584686285797218 9143506272530 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1366 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571753136265 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1365
     have qq1367 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq1366
     have qq1368 := HeckeWeil.Money.payLeft _ _ _ qq1113 _ (HeckeWeil.Money.payLeft _ _ _ qq1083 _ qq1367)
     let qq1369 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 746302655449999999999999999999999999999999999999999999999999999999999999999999999999999999999999999593829792069748
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1083
     let qq1370 := qq1369 + qq1113
     have qq1371 := HeckeWeil.Money.payScale 4571753136265 2 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 746302655449999999999999999999999999999999999999999999999999999999999999999999999999999999999999999584686285797218
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1083 + qq1113 + qq1358) (qq1370 + qq1358) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1358 _ qq1368)
     have qq1372 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1371 (@HeckeWeil.Money.payRight 4571753136265 qq1358 _ qq1370 _ (@HeckeWeil.Money.payLeft 4571753136265 _ _ qq1095 _
       (@HeckeWeil.Money.payLeft 4571753136265 qq1302 qq1289 qq1090 _ qq1295)))
     have qq1374 := HeckeWeil.Money.payLeaf 746302655449999999999999999999999999999999999999999999999999999999999999999999999999999999999999999593829792069748 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009143373930252
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1375 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571753136265 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1374
     have qq1376 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq1375
     let qq1377 := HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257107863735 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (qq1105 + qq1079) + qq1077
     have qq1378 := HeckeWeil.Money.payLeft _ _ _ qq1377 _ (HeckeWeil.Money.payLeft _ _ _ qq1083 _ qq1376)
     let qq1379 := qq1289 + qq1090 + qq1095
     let qq1380 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 746302860249999999999999999999999999999999999999999999999999999999999999999999999999999999999999999602973166000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1083 + qq1377
     have qq1381 := HeckeWeil.Money.payScale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 2 (qq1369 + qq1377 + qq1379) (qq1380 + qq1379) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1379 _ qq1378)
     have qq1382 := HeckeWeil.Money.payRight _ _ _ qq1380 _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ _ qq1095 qq42
       (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 qq1289 qq1087 qq1090 qq42
       (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 qq1243 qq1086 _ qq42 qq1238)))
     have qq1383 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1381 qq1382
     have qq1385 := HeckeWeil.Money.payLeaf 680351430124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999602973166000000 65951430125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1386 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4571753136265 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1385
     have qq1387 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq1386
     have qq1388 := HeckeWeil.Money.payLeft _ _ _ qq1377 _ (HeckeWeil.Money.payLeft _ _ _ qq1083 _ qq1387)
     let qq1389 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4571753136265
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 680351430124999999999999999999999999999999999999999999999999999999999999999999999999999999999999999602973166000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq1083 + qq1377 + qq1096
     have qq1390 := HeckeWeil.Money.payScale 6595143012500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 qq1389 (qq1380 + qq1096) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ qq1096 _ qq1388)
     have qq1391 := HeckeWeil.Money.payScale 6595143012500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 qq1389 (qq1084 + qq1377 + qq1096) 1
       (@HeckeWeil.Money.payLeft 45717531362650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ qq1096 _
       (@HeckeWeil.Money.payLeft 45717531362650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ qq1084 qq1377 _
       (@HeckeWeil.Money.payLeft 45717531362650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ qq1083 _ qq1132)))
     have qq1397 := fun (qq1049 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq1050 : qq47 ≤ qq33) (qq1051 : qq533 < qq534)
       (qq1052 : qq534 ≤ qq535) (qq1053 : qq47 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq48) (qq1054 : qq39 = qq536) (qq1055 : qq537 = qq538) (qq1056 : qq28 = qq539) (qq1057 : qq458 = qq39) (qq1058 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq48) (qq1059 : HeckeWeil.Money.scale 4096 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq1060 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq1061 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       (qq1062 : Real.log (HeckeWeil.Money.NormLemma.qp 624 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (qq1063 : Real.log (HeckeWeil.Money.NormLemma.qp 15624 0) = HeckeWeil.Money.scale 1
       (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (qq1064 : Real.log (HeckeWeil.Money.NormLemma.qp 1023 0) = HeckeWeil.Money.scale 10 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq1065 : Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) (qq1066 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq1067 : Real.log 1 = 0) (qq1068 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq1069 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq1070 : qq25 = qq466) (qq1071 : qq22 = qq467) (qq1072 : qq20 = qq468) (qq1073 : qq30 = qq469) => have qq1103 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq1096 _ qq1085) qq1102
       (HeckeWeil.Money.weakenEq _ _ qq1073) :); have qq1108 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payNeg 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ _ qq30
       (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ _ qq1096 qq30
       (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 qq1099 _ qq1101 qq30 (HeckeWeil.Money.payLeft _ _ _ qq1077 _ qq1080))))
       (HeckeWeil.Money.payLeft _ _ _ qq1096 _ qq1107) (HeckeWeil.Money.flipEq _ _ qq1072) :); have qq1120 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1118 (HeckeWeil.Money.payLeft _ _ _ qq1096 _ qq1119) (HeckeWeil.Money.flipEq _ _ qq1071) :);
       have qq1121 := (HeckeWeil.Money.stepLL _ _ _ qq1103 (HeckeWeil.Money.stepLL _ _ _ qq1108 qq1120) :); have qq1128 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq1096 _ qq1123) qq1127
       (HeckeWeil.Money.weakenEq _ _ qq1070) :); have qq1142 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1136 qq1141 (@HeckeWeil.Money.flipEq _ _ qq1069) :); have qq1145 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ qq1096 _ qq1140) qq1144 (@HeckeWeil.Money.flipEq _ _ qq1068) :); have qq1146 := (HeckeWeil.Money.stepLL _ _ _ qq1128 (HeckeWeil.Money.stepLL _ _ _ qq1142 qq1145) :);
       have qq1151 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1150 (@HeckeWeil.Money.payZero 102400102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999929257041692596 _)
       (HeckeWeil.Money.weakenEq _ _ qq1067) :); have qq1168 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq1154 _ qq1152) qq1167 (@HeckeWeil.Money.weakenEq _ _ qq1065) :);
       have qq1178 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq1154 _ qq1166) qq1177 (@HeckeWeil.Money.weakenEq _ _ qq1064) :); have qq1179 := (HeckeWeil.Money.stepLL _ _ _ qq1151
       (HeckeWeil.Money.stepLL _ _ _ qq1168 qq1178) :); have qq1191 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 qq1158 qq1160 _ _ (HeckeWeil.Money.payRight _ _ _ qq1156 _ qq1155)) qq1190
       (@HeckeWeil.Money.weakenEq _ _ qq1063) :); have qq1204 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq1184 _ qq1193) qq1203 (@HeckeWeil.Money.weakenEq _ _ qq1062) :);
       have qq1224 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq1198 _ qq1207) qq1223 (@HeckeWeil.Money.weakenEq _ _ qq1061) :); have qq1234 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ qq1214 _ qq1222) qq1233 (@HeckeWeil.Money.weakenEq _ _ qq1060) :); have qq1235 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq1191 qq1204)
       (HeckeWeil.Money.stepLL _ _ _ qq1224 qq1234) :); have qq1236 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq1121 qq1146) (HeckeWeil.Money.stepLL _ _ _ qq1179 qq1235) :);
       have qq1249 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1246 qq1248 (HeckeWeil.Money.weakenEq _ _ qq1057) :); have qq1263 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq1245 _ qq1253) qq1262
       (HeckeWeil.Money.weakenEq _ _ qq1056) :); have qq1281 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1273 qq1280 (HeckeWeil.Money.weakenEq _ _ qq1055) :); have qq1282 := (HeckeWeil.Money.stepLL _ _ _ qq1249
       (HeckeWeil.Money.stepLL _ _ _ qq1263 qq1281) :); have qq1292 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1284 qq1291 (HeckeWeil.Money.weakenEq _ _ qq1054) :); have qq1305 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1301 qq1304
       (@HeckeWeil.Money.flipEq qq47 _ qq1053) :); have qq1322 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1315 qq1321 qq1059 :); have qq1323 := (HeckeWeil.Money.stepLL _ _ _ qq1292 (HeckeWeil.Money.stepLL _ _ _ qq1305 qq1322) :);
       have qq1328 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1325 qq1327 qq1058 :); have qq1339 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1333 qq1338 qq1052 :); have qq1353 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1351 qq1352 qq1051 :);
       have qq1354 := (HeckeWeil.Money.stepLT _ _ _ qq1328 (HeckeWeil.Money.stepLT _ _ _ qq1339 qq1353) :); have qq1360 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq1346 _ qq1355) qq1359 qq1050 :);
       have qq1373 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1364 qq1372 qq1049 :); have qq1392 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1390 qq1391 qq1066 :); have qq1396 := (fun (qq1074 : qq20 ≤ qq540) =>
       have qq1384 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ qq1370 _ qq20
       (@HeckeWeil.Money.payRight 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 _ qq1113 qq1369 qq20 (HeckeWeil.Money.payLeft _ _ _ qq1077 _ qq1106))) qq1383 qq1074 :);
       have qq1393 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq1360 qq1373) (HeckeWeil.Money.stepLT _ _ _ qq1384 qq1392) :); have qq1394 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq1282 qq1323)
       (HeckeWeil.Money.stepTT _ _ _ qq1354 qq1393) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq1236 qq1394) :) :); (HeckeWeil.Money.refuteLe _ _ qq1396 :)
     let qq1403 := HeckeWeil.Money.scale 2 qq370
     have qq1404 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq368 + (qq1403 + HeckeWeil.Money.scale 2 qq19)) _ (@HeckeWeil.Money.payLeft 2 qq388 _ qq380 qq41 (@HeckeWeil.Money.payLeaf 4 2 qq41))
     have qq1405 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6 qq41) _ (HeckeWeil.Money.payLeaf 2 2 qq367)
     have qq1406 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq368 + (qq1403 + HeckeWeil.Money.scale 2 qq19)) _ qq1405
     have qq1407 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1404 qq1406
     let qq1409 := HeckeWeil.Money.scale 4 qq367
     have qq1410 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 qq19) _ (HeckeWeil.Money.payLeaf 0 2 qq370)
     have qq1411 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq368) _ qq1410
     have qq1412 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6 qq41 + qq1409) _ qq1411
     have qq1413 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq370 + HeckeWeil.Money.scale 2 qq19) _ (HeckeWeil.Money.payLeaf 0 2 qq368)
     have qq1414 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6 qq41 + qq1409) _ qq1413
     let qq1415 := HeckeWeil.Money.scale 2 qq368
     have qq1416 := HeckeWeil.Money.payLeft _ _ _ (qq1415 + (HeckeWeil.Money.scale 0 qq370 + HeckeWeil.Money.scale 2 qq19)) _ (@HeckeWeil.Money.payLeft 2 _ _ qq1409 qq41 (@HeckeWeil.Money.payLeaf 6 2 qq41))
     have qq1417 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1414 qq1416
     let qq1419 := HeckeWeil.Money.scale 8 qq41 + qq1409
     have qq1420 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq370) _ (HeckeWeil.Money.payLeaf 0 2 qq19)
     have qq1421 := HeckeWeil.Money.payRight _ _ _ qq1419 _ (HeckeWeil.Money.payRight _ _ _ qq1415 _ qq1420)
     let qq1423 := qq388 + qq1409
     let qq1424 := qq1415 + (qq1403 + qq394)
     have qq1425 := HeckeWeil.Money.payScale 1 4 (qq1423 + qq1424) (qq1419 + qq1424) qq41 (@HeckeWeil.Money.payLeft 4 _ qq1419 _ qq41 (@HeckeWeil.Money.payLeft 4 qq388 _ qq1409 qq41 (@HeckeWeil.Money.payLeaf 4 4 qq41)))
     have qq1427 := HeckeWeil.Money.payRight _ _ _ qq389 _ (@HeckeWeil.Money.payRight 1 _ _ qq1415 qq19 (@HeckeWeil.Money.payRight 1 _ _ qq1403 qq19 (@HeckeWeil.Money.payLeaf 1 1 qq19)))
     have qq1432 := fun (qq1398 : qq368 = qq368) (qq1399 : qq370 = qq370) (qq1400 : qq19 < qq370) (qq1401 : qq388 < qq19) => have qq1408 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ qq389 qq368
       (@HeckeWeil.Money.payLeft 2 _ _ _ qq368 (@HeckeWeil.Money.payLeaf 0 2 qq368))) qq1407 (HeckeWeil.Money.weakenEq _ _ qq1398) :); have qq1418 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1412 qq1417 (HeckeWeil.Money.weakenEq _ _ qq1399) :);
       have qq1422 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1421 (@HeckeWeil.Money.payRight 2 _ _ qq1419 qq370 (@HeckeWeil.Money.payRight 2 _ _ qq1415 qq370 (@HeckeWeil.Money.payLeft 2 _ qq1403 qq394 qq370
       (HeckeWeil.Money.payLeaf 0 2 qq370)))) qq1400 :); have qq1426 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1425 (@HeckeWeil.Money.payRight 1 qq1424 _ qq1423 qq19 (@HeckeWeil.Money.payRight 1 _ _ qq1415 qq19
       (@HeckeWeil.Money.payRight 1 qq394 _ qq1403 qq19 (HeckeWeil.Money.payLeaf 0 1 qq19)))) qq1401 :); have qq1431 := (fun (qq1402 : qq380 ≤ qq19) => have qq1428 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payScale 1 2 _ _ qq367 (@HeckeWeil.Money.payLeft 2 qq389 qq1423 _ qq367 (@HeckeWeil.Money.payRight 2 qq380 qq1409 qq388 qq367 (HeckeWeil.Money.payLeaf 2 2 qq367)))) qq1427 qq1402 :);
       have qq1429 := (HeckeWeil.Money.stepTT _ _ _ qq1422 (HeckeWeil.Money.stepTL _ _ _ qq1426 qq1428) :); have qq1430 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq1408 qq1418) qq1429 :);
       (HeckeWeil.Money.crash _ qq1430 :) :); (HeckeWeil.Money.refuteLe _ _ qq1431 :)
     let qq1462 := HeckeWeil.Money.scale 439999940000 qq30
     let qq1463 := HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq1462
     have qq1464 := HeckeWeil.Money.payLeaf 1320000900000 879999880000 qq28
     let qq1465 := HeckeWeil.Money.scale 720000000000 qq33
     have qq1466 := HeckeWeil.Money.payLeft _ _ _ qq1463 _ (HeckeWeil.Money.payRight _ _ _ qq1465 _ qq1464)
     have qq1467 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42009538128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000
       (Real.log 1))) _ qq1466
     let qq1468 := HeckeWeil.Money.scale 240000000000 qq22
     let qq1469 := HeckeWeil.Money.scale 240000000000 qq25
     let qq1470 := qq1468 + qq1469
     let qq1471 := HeckeWeil.Money.scale 240000000000 qq39
     let qq1472 := qq1471 + HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0))
     let qq1473 := HeckeWeil.Money.scale 480000000000 qq42
     let qq1474 := HeckeWeil.Money.scale 20000030000 qq463
     let qq1475 := qq1473 + qq1474
     let qq1476 := qq1472 + qq1475
     let qq1477 := HeckeWeil.Money.scale 480000000000 qq20 + qq1470 + qq1476
     let qq1478 := HeckeWeil.Money.scale 20000030000 qq446
     let qq1479 := qq1478 + HeckeWeil.Money.scale 40000060000 qq447
     let qq1480 := HeckeWeil.Money.scale 20000030000 qq449
     let qq1481 := HeckeWeil.Money.scale 20000030000 qq450
     let qq1482 := qq1480 + qq1481
     let qq1483 := HeckeWeil.Money.scale 20000030000 qq454
     let qq1484 := HeckeWeil.Money.scale 40000060000 qq452
     let qq1485 := qq1482 + (qq1483 + qq1484)
     let qq1486 := HeckeWeil.Money.scale 720000000000 qq534
     let qq1487 := HeckeWeil.Money.scale 720000000000 qq535
     let qq1488 := qq1487 + HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
     let qq1489 := qq1486 + qq1488
     let qq1490 := qq1489 + (HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 720000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let qq1491 := HeckeWeil.Money.scale 20000030000 qq462 + qq1479 + qq1485 + qq1490
     have qq1492 := HeckeWeil.Money.payLeft _ _ _ qq1491 _ (HeckeWeil.Money.payLeft _ _ _ qq1477 _ qq1467)
     let qq1493 := qq1465 + HeckeWeil.Money.scale 1320000900000 qq28
     let qq1494 := HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42009538128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) + (qq1493 + qq1463)
     let qq1495 := qq1465 + HeckeWeil.Money.scale 2200000780000 qq28 + qq1463
     let qq1496 := HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42009538128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) + qq1495
     have qq1497 := HeckeWeil.Money.payScale 439999940000 2 (qq1494 + qq1477 + qq1491) (qq1496 + qq1477 + qq1491) qq28 qq1492
     have qq1498 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42009538128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1))) _
       (@HeckeWeil.Money.payRight 439999940000 qq1463 _ qq1493 qq30 (@HeckeWeil.Money.payRight 439999940000 qq1462 _ _ qq30 (@HeckeWeil.Money.payLeaf 439999940000 439999940000 qq30)))
     have qq1499 := HeckeWeil.Money.payLeft _ _ _ qq1491 _ (HeckeWeil.Money.payLeft _ _ _ qq1477 _ qq1498)
     have qq1501 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42009538128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000
       (Real.log 1)) + (qq1493 + (HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 879999880000 qq30))) _ (@HeckeWeil.Money.payLeft 439999940000 _ _ qq1476 qq20
       (@HeckeWeil.Money.payLeft 439999940000 _ _ qq1470 qq20 (@HeckeWeil.Money.payLeaf 40000060000 439999940000 qq20)))
     have qq1503 := HeckeWeil.Money.payLeft _ _ _ qq1469 _ (HeckeWeil.Money.payLeaf 0 240000000000 qq22)
     let qq1504 := HeckeWeil.Money.scale 40000060000 qq20
     have qq1505 := HeckeWeil.Money.payLeft _ _ _ qq1476 _ (HeckeWeil.Money.payRight _ _ _ qq1504 _ qq1503)
     have qq1506 := HeckeWeil.Money.payLeft _ _ _ qq1491 _ (HeckeWeil.Money.payRight _ _ _ qq1494 _ qq1505)
     have qq1507 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42009538128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1))) _
       (@HeckeWeil.Money.payLeft 1440000000000 qq1493 _ qq1463 qq28 (@HeckeWeil.Money.payRight 1440000000000 _ _ qq1465 qq28 (@HeckeWeil.Money.payLeaf 1320000900000 1440000000000 qq28)))
     let qq1508 := qq1504 + (qq637 + qq1469) + qq1476
     have qq1509 := HeckeWeil.Money.payLeft _ _ _ qq1491 _ (HeckeWeil.Money.payLeft _ _ _ qq1508 _ qq1507)
     let qq1510 := HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42009538128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000
       (Real.log 1)) + (qq1465 + HeckeWeil.Money.scale 2760000900000 qq28 + qq1463)
     have qq1511 := HeckeWeil.Money.payScale 240000000000 6 (qq1494 + qq1508 + qq1491) (qq1510 + qq1508 + qq1491) qq28 qq1509
     have qq1514 := HeckeWeil.Money.payLeft _ _ _ qq1476 _ (@HeckeWeil.Money.payRight 240000000000 qq1470 _ qq1504 qq25 (@HeckeWeil.Money.payRight 240000000000 qq1469 _ qq1468 qq25 (@HeckeWeil.Money.payLeaf 240000000000 240000000000 qq25)))
     have qq1515 := HeckeWeil.Money.payLeft _ _ _ qq1491 _ (HeckeWeil.Money.payRight _ _ _ qq1510 _ qq1514)
     have qq1517 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42009538128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1))) _
       (@HeckeWeil.Money.payLeft 600000900000 _ _ qq1463 qq28 (@HeckeWeil.Money.payRight 600000900000 _ _ qq1465 qq28 (@HeckeWeil.Money.payLeaf 2160000000000 600000900000 qq28)))
     let qq1518 := qq1504 + (qq1468 + HeckeWeil.Money.scale 480000000000 qq25)
     let qq1519 := qq1518 + qq1476
     have qq1520 := HeckeWeil.Money.payLeft _ _ _ qq1491 _ (HeckeWeil.Money.payLeft _ _ _ qq1519 _ qq1517)
     let qq1521 := qq1465 + HeckeWeil.Money.scale 2160000000000 qq28
     let qq1522 := qq1521 + qq1463
     let qq1523 := HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42009538128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) + qq1522
     have qq1524 := HeckeWeil.Money.payScale 20000030000 30 (qq1523 + qq1519 + qq1491) (qq1510 + qq1519 + qq1491) qq28 qq1520
     have qq1525 := HeckeWeil.Money.payRight _ _ _ qq1518 _ (@HeckeWeil.Money.payRight 20000030000 qq1475 _ qq1472 qq463 (@HeckeWeil.Money.payRight 20000030000 qq1474 _ qq1473 qq463 (@HeckeWeil.Money.payLeaf 20000030000 20000030000 qq463)))
     have qq1526 := HeckeWeil.Money.payLeft _ _ _ qq1491 _ (HeckeWeil.Money.payRight _ _ _ qq1523 _ qq1525)
     have qq1528 := HeckeWeil.Money.payLeft _ _ _ qq1490 _ (@HeckeWeil.Money.payLeft 20000030000 _ _ qq1485 qq462 (@HeckeWeil.Money.payLeft 20000030000 _ _ qq1479 qq462 (@HeckeWeil.Money.payLeaf 0 20000030000 qq462)))
     have qq1529 := HeckeWeil.Money.payRight _ _ _ (qq1523 + (qq1518 + (qq1472 + (qq1473 + HeckeWeil.Money.scale 40000060000 qq463)))) _ qq1528
     have qq1531 := HeckeWeil.Money.payLeaf 480000000000 240000000000 (Real.log 1)
     have qq1532 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42009538128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1531
     have qq1533 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1) _ qq1532
     have qq1534 := HeckeWeil.Money.payLeft _ _ _ qq1519 _ (HeckeWeil.Money.payLeft _ _ _ qq1522 _ qq1533)
     let qq1535 := HeckeWeil.Money.scale 0 qq462
     let qq1536 := qq1535 + qq1479
     let qq1537 := qq1536 + qq1485
     let qq1538 := qq1537 + qq1490
     have qq1541 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@HeckeWeil.Money.payRight 240000000000 _ qq1488 qq1486 _ (@HeckeWeil.Money.payRight 240000000000 _ _ qq1487 _ (@HeckeWeil.Money.payLeaf 0 240000000000 _)))
     let qq1542 := HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42009538128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 480000000000 (Real.log 1)) + qq1522
     let qq1543 := qq1542 + qq1519
     have qq1544 := HeckeWeil.Money.payRight _ _ _ qq1543 _ (HeckeWeil.Money.payRight _ _ _ qq1537 _ qq1541)
     let qq1545 := qq1486 + (qq1487 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))
     let qq1546 := qq1537 + (qq1545 + (HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 720000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq1547 := HeckeWeil.Money.payScale 240000000000 1 (qq1543 + qq1546) (qq1543 + (qq1537 + (qq1489 + (HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) qq1544
     have qq1548 := HeckeWeil.Money.payLeaf 0 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))
     have qq1549 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) _ qq1548
     have qq1550 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1549
     have qq1551 := HeckeWeil.Money.payRight _ _ _ qq1537 _ (HeckeWeil.Money.payRight _ _ _ qq1489 _ qq1550)
     have qq1552 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1547 (HeckeWeil.Money.payRight _ _ _ qq1543 _ qq1551)
     have qq1553 := HeckeWeil.Money.payRight _ _ _ qq1518 _ (@HeckeWeil.Money.payLeft 240000000000 qq1472 _ qq1475 _ (@HeckeWeil.Money.payRight 240000000000 _ _ qq1471 _ (@HeckeWeil.Money.payLeaf 240000000000 240000000000 _)))
     have qq1554 := HeckeWeil.Money.payLeft _ _ _ qq1546 _ (HeckeWeil.Money.payRight _ _ _ qq1542 _ qq1553)
     have qq1556 := HeckeWeil.Money.payLeaf 42007138128630000 2400000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1557 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240000000000 (Real.log 1)) _ qq1556
     have qq1558 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1) _ qq1557
     let qq1559 := qq1518 + (qq1471 + HeckeWeil.Money.scale 480000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0)) + qq1475)
     have qq1560 := HeckeWeil.Money.payLeft _ _ _ qq1559 _ (HeckeWeil.Money.payLeft _ _ _ qq1522 _ qq1558)
     let qq1561 := HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42007138128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 240000000000 (Real.log 1)) + qq1522 + qq1559
     have qq1562 := HeckeWeil.Money.payScale 240000000000 10 (qq1561 + qq1546) (HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42009538128630000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 240000000000 (Real.log 1)) + qq1522 + qq1559 + qq1546) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1546 _ qq1560)
     have qq1563 := HeckeWeil.Money.payLeaf 240000000000 240000000000 (Real.log 1)
     have qq1564 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42009538128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1563
     have qq1565 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1) _ qq1564
     have qq1566 := HeckeWeil.Money.payLeft _ _ _ qq1559 _ (HeckeWeil.Money.payLeft _ _ _ qq1522 _ qq1565)
     have qq1567 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1562 (HeckeWeil.Money.payLeft _ _ _ qq1546 _ qq1566)
     have qq1569 := HeckeWeil.Money.payLeaf 0 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))
     have qq1570 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq1569
     have qq1571 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 480000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1570
     have qq1572 := HeckeWeil.Money.payRight _ _ _ qq1537 _ (HeckeWeil.Money.payRight _ _ _ qq1545 _ qq1571)
     have qq1573 := HeckeWeil.Money.payScale 240000000000 1 (qq1561 + (qq1537 + (qq1545 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 240000000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 480000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))
       (qq1561 + (qq1537 + (qq1545 + (HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 240000000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 480000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) (HeckeWeil.Money.payRight _ _ _ qq1561 _ qq1572)
     have qq1574 := HeckeWeil.Money.payLeaf 480000000000 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq1575 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1574
     have qq1576 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq1575
     have qq1577 := HeckeWeil.Money.payRight _ _ _ qq1537 _ (HeckeWeil.Money.payRight _ _ _ qq1545 _ qq1576)
     have qq1578 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1573 (HeckeWeil.Money.payRight _ _ _ qq1561 _ qq1577)
     have qq1579 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 240000000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 480000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@HeckeWeil.Money.payRight 240000000000 _ qq1488 qq1486 _ (@HeckeWeil.Money.payRight 240000000000 _ _ qq1487 _ (@HeckeWeil.Money.payLeaf 0 240000000000 _)))
     have qq1580 := HeckeWeil.Money.payRight _ _ _ qq1561 _ (HeckeWeil.Money.payRight _ _ _ qq1537 _ qq1579)
     have qq1583 := HeckeWeil.Money.payLeaf 0 480000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq1584 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1583
     have qq1585 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq1584
     have qq1586 := HeckeWeil.Money.payRight _ _ _ qq1537 _ (HeckeWeil.Money.payRight _ _ _ qq1489 _ qq1585)
     let qq1587 := HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42007138128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1)) + qq1522 + qq1559
     let qq1588 := qq1537 + (qq1489 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 480000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq1589 := HeckeWeil.Money.payScale 240000000000 2 (qq1587 + (qq1537 + (qq1489 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 240000000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (qq1587 + qq1588) (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq1587 _ qq1586)
     have qq1590 := HeckeWeil.Money.payLeaf 0 240000000000 (Real.log 1)
     have qq1591 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42007138128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1590
     have qq1592 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1) _ qq1591
     have qq1593 := HeckeWeil.Money.payLeft _ _ _ qq1559 _ (HeckeWeil.Money.payLeft _ _ _ qq1522 _ qq1592)
     have qq1594 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1589 (HeckeWeil.Money.payLeft _ _ _ qq1588 _ qq1593)
     have qq1595 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1570
     have qq1596 := HeckeWeil.Money.payRight _ _ _ qq1537 _ (HeckeWeil.Money.payRight _ _ _ qq1489 _ qq1595)
     have qq1598 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42007138128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1))) _
       (@HeckeWeil.Money.payRight 720000000000 _ qq1463 qq1521 _ (@HeckeWeil.Money.payLeft 720000000000 _ _ qq1462 _ (@HeckeWeil.Money.payLeaf 0 720000000000 _)))
     let qq1599 := qq1537 + (qq1489 + (HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 0
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq1600 := HeckeWeil.Money.payLeft _ _ _ qq1599 _ (HeckeWeil.Money.payLeft _ _ _ qq1559 _ qq1598)
     have qq1601 := HeckeWeil.Money.payLeaf 0 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq1602 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq1601
     have qq1603 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq1602
     have qq1604 := HeckeWeil.Money.payRight _ _ _ qq1537 _ (HeckeWeil.Money.payRight _ _ _ qq1489 _ qq1603)
     let qq1605 := qq1521 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq1462)
     let qq1606 := HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42007138128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1)) + qq1605 + qq1559
     let qq1607 := qq1606 + qq1538
     have qq1608 := HeckeWeil.Money.payScale 720000000000 1 (qq1606 + qq1599) qq1607 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq1606 _ qq1604)
     have qq1609 := HeckeWeil.Money.payLeaf 720000000000 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have qq1610 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq1609
     have qq1611 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0))) _ qq1610
     have qq1612 := HeckeWeil.Money.payRight _ _ _ qq1537 _ (HeckeWeil.Money.payRight _ _ _ qq1489 _ qq1611)
     have qq1613 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1608 (HeckeWeil.Money.payRight _ _ _ qq1606 _ qq1612)
     have qq1615 := HeckeWeil.Money.payLeaf 42007138128630000 1440000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1616 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log 1)) _ qq1615
     have qq1617 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1) _ qq1616
     have qq1618 := HeckeWeil.Money.payLeft _ _ _ qq1559 _ (HeckeWeil.Money.payLeft _ _ _ qq1605 _ qq1617)
     have qq1619 := HeckeWeil.Money.payScale 720000000000 2 qq1607 (HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42008578128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0
       (Real.log 1)) + qq1605 + qq1559 + qq1538) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1538 _ qq1618)
     have qq1620 := HeckeWeil.Money.payLeaf 0 720000000000 (Real.log 1)
     have qq1621 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42008578128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq1620
     have qq1622 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1) _ qq1621
     have qq1623 := HeckeWeil.Money.payLeft _ _ _ qq1559 _ (HeckeWeil.Money.payLeft _ _ _ qq1605 _ qq1622)
     have qq1624 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1619 (HeckeWeil.Money.payLeft _ _ _ qq1538 _ qq1623)
     have qq1626 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 480000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0))) _ (HeckeWeil.Money.payLeaf 0 240000000000 qq39)
     have qq1627 := HeckeWeil.Money.payRight _ _ _ qq1518 _ (HeckeWeil.Money.payLeft _ _ _ qq1475 _ qq1626)
     let qq1628 := HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42008578128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) + qq1605
     have qq1629 := HeckeWeil.Money.payLeft _ _ _ qq1538 _ (HeckeWeil.Money.payRight _ _ _ qq1628 _ qq1627)
     let qq1630 := qq755 + HeckeWeil.Money.scale 480000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0))
     have qq1631 := HeckeWeil.Money.payRight _ _ _ qq1630 _ (@HeckeWeil.Money.payLeft 480000000000 qq1473 _ qq1474 qq42 (@HeckeWeil.Money.payLeaf 480000000000 480000000000 qq42))
     have qq1632 := HeckeWeil.Money.payRight _ _ _ qq1628 _ (HeckeWeil.Money.payRight _ _ _ qq1518 _ qq1631)
     let qq1633 := HeckeWeil.Money.scale 960000000000 qq42 + qq1474
     let qq1634 := qq1630 + qq1633
     let qq1635 := qq1518 + qq1634
     let qq1636 := qq1628 + qq1635
     have qq1637 := HeckeWeil.Money.payScale 240000000000 2 (qq1628 + (qq1518 + (qq1630 + qq1475)) + qq1538) (qq1636 + qq1538) qq42 (HeckeWeil.Money.payLeft _ _ _ qq1538 _ qq1632)
     have qq1641 := HeckeWeil.Money.payRight _ _ _ qq1536 _ (@HeckeWeil.Money.payRight 20000030000 _ _ qq1482 qq454 (@HeckeWeil.Money.payLeft 20000030000 _ qq1483 qq1484 qq454 (@HeckeWeil.Money.payLeaf 0 20000030000 qq454)))
     have qq1642 := HeckeWeil.Money.payRight _ _ _ qq1636 _ (HeckeWeil.Money.payLeft _ _ _ qq1490 _ qq1641)
     have qq1643 := HeckeWeil.Money.payLeaf 42008578128630000 20000030000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1644 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 720000000000 (Real.log 1)) _ qq1643
     have qq1645 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1) _ qq1644
     have qq1646 := HeckeWeil.Money.payLeft _ _ _ qq1635 _ (HeckeWeil.Money.payLeft _ _ _ qq1605 _ qq1645)
     let qq1647 := HeckeWeil.Money.scale 0 qq454
     let qq1648 := qq1647 + qq1484
     have qq1649 := HeckeWeil.Money.payLeft _ _ _ (qq1536 + (qq1482 + qq1648) + qq1490) _ qq1646
     have qq1650 := HeckeWeil.Money.payRight _ _ _ qq1536 _ (@HeckeWeil.Money.payLeft 20000030000 qq1482 _ qq1648 qq449 (@HeckeWeil.Money.payLeft 20000030000 qq1480 _ qq1481 qq449 (@HeckeWeil.Money.payLeaf 20000030000 20000030000 qq449)))
     let qq1651 := HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42008598128660000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) + qq1605 + qq1635
     have qq1652 := HeckeWeil.Money.payRight _ _ _ qq1651 _ (HeckeWeil.Money.payLeft _ _ _ qq1490 _ qq1650)
     have qq1653 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1649 qq1652
     let qq1655 := HeckeWeil.Money.scale 40000060000 qq449 + qq1481
     have qq1656 := HeckeWeil.Money.payRight _ _ _ qq1655 _ (@HeckeWeil.Money.payRight 40000060000 _ qq1484 qq1647 qq452 (@HeckeWeil.Money.payLeaf 0 40000060000 qq452))
     have qq1657 := HeckeWeil.Money.payLeft _ _ _ qq1490 _ (HeckeWeil.Money.payRight _ _ _ qq1536 _ qq1656)
     let qq1658 := HeckeWeil.Money.scale 0 qq452
     have qq1659 := HeckeWeil.Money.payScale 20000030000 2 (qq1651 + (qq1536 + (qq1655 + (qq1647 + qq1658)) + qq1490)) (qq1651 + (qq1536 + (qq1655 + qq1648) + qq1490)) qq452 (HeckeWeil.Money.payRight _ _ _ qq1651 _ qq1657)
     have qq1660 := HeckeWeil.Money.payRight _ _ _ qq1536 _ (@HeckeWeil.Money.payRight 20000030000 _ _ qq1655 qq454 (@HeckeWeil.Money.payLeft 20000030000 qq1647 qq1483 qq1658 qq454 (@HeckeWeil.Money.payLeaf 0 20000030000 qq454)))
     have qq1661 := HeckeWeil.Money.payRight _ _ _ qq1651 _ (HeckeWeil.Money.payLeft _ _ _ qq1490 _ qq1660)
     have qq1663 := HeckeWeil.Money.payLeft _ _ _ (qq1483 + qq1658) _ (@HeckeWeil.Money.payLeft 20000030000 qq1480 _ qq1481 qq449 (@HeckeWeil.Money.payLeaf 20000030000 20000030000 qq449))
     have qq1664 := HeckeWeil.Money.payLeft _ _ _ qq1490 _ (HeckeWeil.Money.payRight _ _ _ qq1536 _ qq1663)
     have qq1665 := HeckeWeil.Money.payLeft _ _ _ (qq1483 + qq1658) _ (@HeckeWeil.Money.payRight 20000030000 qq1481 _ qq1480 qq450 (@HeckeWeil.Money.payLeaf 20000030000 20000030000 qq450))
     have qq1666 := HeckeWeil.Money.payLeft _ _ _ qq1490 _ (HeckeWeil.Money.payRight _ _ _ qq1536 _ qq1665)
     let qq1667 := qq1480 + HeckeWeil.Money.scale 40000060000 qq450 + (qq1483 + qq1658)
     have qq1668 := HeckeWeil.Money.payLeft _ _ _ qq1667 _ (@HeckeWeil.Money.payRight 20000030000 qq1479 _ qq1535 qq446 (@HeckeWeil.Money.payLeft 20000030000 qq1478 _ _ qq446 (@HeckeWeil.Money.payLeaf 20000030000 20000030000 qq446)))
     have qq1669 := HeckeWeil.Money.payRight _ _ _ qq1651 _ (HeckeWeil.Money.payLeft _ _ _ qq1490 _ qq1668)
     have qq1670 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq1651 _ qq1666) qq1669
     have qq1673 := HeckeWeil.Money.payLeft _ _ _ qq1667 _ (@HeckeWeil.Money.payRight 20000030000 qq1479 _ qq1535 qq447 (@HeckeWeil.Money.payRight 20000030000 _ _ qq1478 qq447 (@HeckeWeil.Money.payLeaf 40000060000 20000030000 qq447)))
     have qq1674 := HeckeWeil.Money.payRight _ _ _ qq1651 _ (HeckeWeil.Money.payLeft _ _ _ qq1490 _ qq1673)
     have qq1675 := HeckeWeil.Money.payLeft _ _ _ qq1667 _ (@HeckeWeil.Money.payRight 20000030000 _ _ qq1535 qq447 (@HeckeWeil.Money.payRight 20000030000 _ _ qq1478 qq447 (@HeckeWeil.Money.payLeaf 60000090000 20000030000 qq447)))
     have qq1676 := HeckeWeil.Money.payRight _ _ _ qq1651 _ (HeckeWeil.Money.payLeft _ _ _ qq1490 _ qq1675)
     have qq1677 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1674 qq1676
     have qq1679 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq1462) _ (@HeckeWeil.Money.payRight 720000000000 _ _ qq1465 qq28
       (@HeckeWeil.Money.payLeaf 1440000000000 720000000000 qq28))
     have qq1680 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42008598128660000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000
       (Real.log 1))) _ qq1679
     let qq1681 := qq1535 + (qq1478 + HeckeWeil.Money.scale 80000120000 qq447) + qq1667
     let qq1682 := qq1681 + qq1490
     have qq1683 := HeckeWeil.Money.payLeft _ _ _ qq1682 _ (HeckeWeil.Money.payLeft _ _ _ qq1635 _ qq1680)
     have qq1684 := HeckeWeil.Money.payLeaf 0 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have qq1685 := HeckeWeil.Money.payRight _ _ _ (qq1465 + HeckeWeil.Money.scale 1440000000000 qq28) _ (HeckeWeil.Money.payLeft _ _ _ qq1462 _ qq1684)
     have qq1686 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42008598128660000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000
       (Real.log 1))) _ qq1685
     have qq1687 := HeckeWeil.Money.payLeft _ _ _ qq1682 _ (HeckeWeil.Money.payLeft _ _ _ qq1635 _ qq1686)
     have qq1688 := HeckeWeil.Money.payLeaf 720000000000 720000000000 qq33
     have qq1689 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1440000000000 qq28) _ qq1688
     have qq1690 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42008598128660000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1))) _
       (HeckeWeil.Money.payLeft _ _ _ qq1463 _ qq1689)
     have qq1691 := HeckeWeil.Money.payLeft _ _ _ qq1682 _ (HeckeWeil.Money.payLeft _ _ _ qq1635 _ qq1690)
     have qq1692 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1687 qq1691
     have qq1694 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 240000000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@HeckeWeil.Money.payRight 720000000000 _ qq1488 qq1486 qq535 (@HeckeWeil.Money.payLeft 720000000000 qq1268 qq1487 _ qq535 (@HeckeWeil.Money.payLeaf 0 720000000000 qq535)))
     let qq1695 := HeckeWeil.Money.scale 1440000000000 qq33
     let qq1696 := HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42008598128660000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000
       (Real.log 1)) + (qq1695 + HeckeWeil.Money.scale 1440000000000 qq28 + qq1463) + qq1635
     have qq1697 := HeckeWeil.Money.payRight _ _ _ qq1696 _ (HeckeWeil.Money.payRight _ _ _ qq1681 _ qq1694)
     let qq1698 := qq1681 + (qq1486 + (qq1268 + HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) + (HeckeWeil.Money.scale 240000000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 720000000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq1699 := qq1696 + qq1698
     have qq1700 := HeckeWeil.Money.payScale 720000 1000000 qq1699 (qq1696 + qq1682) qq535 qq1697
     have qq1701 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42008598128660000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1))) _
       (@HeckeWeil.Money.payLeft 720000720000 _ _ qq1463 qq28 (@HeckeWeil.Money.payRight 720000720000 _ _ qq1695 qq28 (@HeckeWeil.Money.payLeaf 1440000000000 720000720000 qq28)))
     have qq1702 := HeckeWeil.Money.payLeft _ _ _ qq1698 _ (HeckeWeil.Money.payLeft _ _ _ qq1635 _ qq1701)
     let qq1703 := HeckeWeil.Money.scale 2160000720000 qq28
     let qq1704 := qq1695 + qq1703 + qq1463
     let qq1705 := HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42008598128660000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) + qq1704
     have qq1706 := HeckeWeil.Money.payScale 720000 1000001 qq1699 (qq1705 + qq1635 + qq1698) qq28 qq1702
     let qq1708 := qq1504 + qq1470
     have qq1709 := HeckeWeil.Money.payRight _ _ _ qq1708 _ (@HeckeWeil.Money.payLeft 240000000000 _ qq1630 qq1633 _ (@HeckeWeil.Money.payRight 240000000000 _ _ qq755 _ (@HeckeWeil.Money.payLeaf 240000000000 240000000000 _)))
     have qq1710 := HeckeWeil.Money.payLeft _ _ _ qq1698 _ (HeckeWeil.Money.payRight _ _ _ qq1705 _ qq1709)
     have qq1711 := HeckeWeil.Money.payLeft _ _ _ qq1634 _ (@HeckeWeil.Money.payRight 240000000000 qq1470 _ qq1504 qq25 (@HeckeWeil.Money.payRight 240000000000 qq1469 _ qq1468 qq25 (@HeckeWeil.Money.payLeaf 240000000000 240000000000 qq25)))
     have qq1712 := HeckeWeil.Money.payLeft _ _ _ qq1698 _ (HeckeWeil.Money.payRight _ _ _ qq1705 _ qq1711)
     have qq1713 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1710 qq1712
     have qq1714 := HeckeWeil.Money.payRight _ _ _ qq1705 _ (@HeckeWeil.Money.payRight 240000000000 _ _ qq1708 qq39 (@HeckeWeil.Money.payLeft 240000000000 _ qq1472 qq1633 qq39 (@HeckeWeil.Money.payLeft 240000000000 qq755 qq1471 _ qq39
       (HeckeWeil.Money.payLeaf 0 240000000000 qq39))))
     let qq1717 := qq1472 + qq1633
     let qq1718 := qq1708 + qq1717
     have qq1719 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 42008598128660000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 29115688054766316 1)
     have qq1720 := HeckeWeil.Money.payLeft _ _ _ qq1718 _ (HeckeWeil.Money.payLeft _ _ _ qq1704 _ qq1719)
     let qq1721 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 42008598128660000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) + qq1704 + qq1718 + qq1698
     have qq1722 := HeckeWeil.Money.payScale 4200791812836 6931 qq1721 (qq1705 + qq1718 + qq1698) 1 (HeckeWeil.Money.payLeft _ _ _ qq1698 _ qq1720)
     have qq1723 := HeckeWeil.Money.payLeaf 42008598128660000 42007918128360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1724 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 720000000000 (Real.log 1)) _ qq1723
     have qq1725 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq1724
     have qq1726 := HeckeWeil.Money.payLeft _ _ _ qq1718 _ (HeckeWeil.Money.payLeft _ _ _ qq1704 _ qq1725)
     let qq1727 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 84016516257020000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) + qq1704 + qq1718 + qq1698
     have qq1728 := HeckeWeil.Money.payScale 4200791812836 10000 qq1721 qq1727 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1698 _ qq1726)
     have qq1730 := HeckeWeil.Money.payLeaf 42014658128390000 42001858128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1731 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 720000000000 (Real.log 1)) _ qq1730
     have qq1732 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ qq1731
     have qq1733 := HeckeWeil.Money.payLeft _ _ _ qq1718 _ (HeckeWeil.Money.payLeft _ _ _ qq1704 _ qq1732)
     let qq1734 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 42014658128390000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) + qq1704 + qq1718 + qq1698
     have qq1735 := HeckeWeil.Money.payScale 4200185812863 10000 qq1734 qq1727 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1698 _ qq1733)
     have qq1736 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 42014658128390000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 29115688054766316 1)
     have qq1737 := HeckeWeil.Money.payLeft _ _ _ qq1718 _ (HeckeWeil.Money.payLeft _ _ _ qq1704 _ qq1736)
     let qq1738 := HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42014658128390000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) + qq1704 + qq1718
     have qq1739 := HeckeWeil.Money.payScale 4200185812863 6932 qq1734 (qq1738 + qq1698) 1 (HeckeWeil.Money.payLeft _ _ _ qq1698 _ qq1737)
     have qq1741 := HeckeWeil.Money.payLeft _ _ _ (qq1268 + HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ (HeckeWeil.Money.payLeaf 0 720000000000 qq534)
     have qq1742 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 240000000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq1741
     have qq1743 := HeckeWeil.Money.payRight _ _ _ qq1738 _ (HeckeWeil.Money.payRight _ _ _ qq1681 _ qq1742)
     have qq1744 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ (HeckeWeil.Money.payLeaf 0 720000000000 qq535)
     have qq1745 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq534) _ qq1744
     have qq1746 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 240000000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq1745
     have qq1747 := HeckeWeil.Money.payRight _ _ _ qq1738 _ (HeckeWeil.Money.payRight _ _ _ qq1681 _ qq1746)
     let qq1749 := qq1465 + qq1703 + qq1463
     have qq1750 := HeckeWeil.Money.payLeaf 42010338128390000 4320000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1751 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 720000000000 (Real.log 1)) _ qq1750
     have qq1752 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1) _ qq1751
     have qq1753 := HeckeWeil.Money.payLeft _ _ _ qq1718 _ (HeckeWeil.Money.payLeft _ _ _ qq1749 _ qq1752)
     let qq1754 := qq1681 + (HeckeWeil.Money.scale 0 qq534 + qq1488 + (HeckeWeil.Money.scale 240000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0)) + HeckeWeil.Money.scale 240000000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 720000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq1755 := HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42010338128390000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) + qq1749 + qq1718
     have qq1756 := HeckeWeil.Money.payScale 720000000000 6 (qq1755 + qq1754) (HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42014658128390000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) + qq1749 + qq1718 + qq1754) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1754 _ qq1753)
     have qq1757 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42014658128390000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1))) _
       (@HeckeWeil.Money.payLeft 720000000000 _ _ qq1463 qq33 (@HeckeWeil.Money.payLeft 720000000000 qq1465 qq1695 qq1703 qq33 qq1688))
     have qq1758 := HeckeWeil.Money.payLeft _ _ _ qq1754 _ (HeckeWeil.Money.payLeft _ _ _ qq1718 _ qq1757)
     have qq1759 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1756 qq1758
     have qq1760 := HeckeWeil.Money.payRight _ _ _ qq1755 _ (@HeckeWeil.Money.payRight 720000000000 _ qq1490 qq1681 qq534 (@HeckeWeil.Money.payLeft 720000000000 _ qq1489 _ qq534 (@HeckeWeil.Money.payLeft 720000000000 _ qq1486 qq1488 qq534
       (HeckeWeil.Money.payLeaf 0 720000000000 qq534))))
     have qq1763 := HeckeWeil.Money.payLeft _ _ _ qq1667 _ (@HeckeWeil.Money.payRight 40000060000 qq1479 _ qq1535 qq447 (@HeckeWeil.Money.payRight 40000060000 _ _ qq1478 qq447 (@HeckeWeil.Money.payLeaf 40000060000 40000060000 qq447)))
     have qq1764 := HeckeWeil.Money.payRight _ _ _ qq1755 _ (HeckeWeil.Money.payLeft _ _ _ qq1490 _ qq1763)
     have qq1765 := HeckeWeil.Money.payLeaf 42010338128390000 40000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1766 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 720000000000 (Real.log 1)) _ qq1765
     have qq1767 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1) _ qq1766
     have qq1768 := HeckeWeil.Money.payLeft _ _ _ qq1718 _ (HeckeWeil.Money.payLeft _ _ _ qq1749 _ qq1767)
     let qq1769 := qq1536 + qq1667 + qq1490
     have qq1770 := HeckeWeil.Money.payScale 40000060000 1 (qq1755 + qq1769) (HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42010378128450000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) + qq1749 + qq1718 + qq1769) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1769 _ qq1768)
     have qq1771 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42010378128450000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1))) _
       (@HeckeWeil.Money.payLeft 40000060000 _ _ qq1463 qq28 (@HeckeWeil.Money.payRight 40000060000 qq1703 _ qq1465 qq28 (@HeckeWeil.Money.payLeaf 2160000720000 40000060000 qq28)))
     have qq1772 := HeckeWeil.Money.payLeft _ _ _ qq1769 _ (HeckeWeil.Money.payLeft _ _ _ qq1718 _ qq1771)
     have qq1773 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1770 qq1772
     let qq1775 := HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42010378128450000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) + qq1495
     have qq1776 := HeckeWeil.Money.payRight _ _ _ qq1775 _ (@HeckeWeil.Money.payLeft 40000060000 _ qq1708 qq1717 qq20 (@HeckeWeil.Money.payLeft 40000060000 qq629 qq1504 qq1470 qq20 (@HeckeWeil.Money.payLeaf 0 40000060000 qq20)))
     have qq1777 := HeckeWeil.Money.payLeaf 42010378128450000 40000060000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1778 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 720000000000 (Real.log 1)) _ qq1777
     have qq1779 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1) _ qq1778
     let qq1780 := qq629 + qq1470
     let qq1781 := qq1780 + qq1717
     have qq1782 := HeckeWeil.Money.payLeft _ _ _ qq1781 _ (HeckeWeil.Money.payLeft _ _ _ qq1495 _ qq1779)
     let qq1783 := HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42010418128510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) + qq1495 + qq1781
     have qq1784 := HeckeWeil.Money.payScale 40000060000 1 (qq1775 + qq1781 + qq1769) (qq1783 + qq1769) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1769 _ qq1782)
     have qq1785 := HeckeWeil.Money.payRight _ _ _ qq1483 _ (HeckeWeil.Money.payLeaf 0 40000060000 qq452)
     have qq1786 := HeckeWeil.Money.payRight _ _ _ (qq1480 + HeckeWeil.Money.scale 40000060000 qq450) _ qq1785
     have qq1787 := HeckeWeil.Money.payLeft _ _ _ qq1490 _ (HeckeWeil.Money.payRight _ _ _ qq1536 _ qq1786)
     have qq1788 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1784 (HeckeWeil.Money.payRight _ _ _ qq1783 _ qq1787)
     have qq1790 := HeckeWeil.Money.payLeft _ _ _ (qq1483 + qq1484) _ (@HeckeWeil.Money.payRight 20000030000 qq1481 _ qq1480 qq450 (@HeckeWeil.Money.payLeaf 20000030000 20000030000 qq450))
     have qq1791 := HeckeWeil.Money.payLeft _ _ _ qq1490 _ (HeckeWeil.Money.payRight _ _ _ qq1536 _ qq1790)
     have qq1792 := HeckeWeil.Money.payLeaf 42010418128510000 80000120000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1793 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 720000000000 (Real.log 1)) _ qq1792
     have qq1794 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1) _ qq1793
     have qq1795 := HeckeWeil.Money.payLeft _ _ _ qq1781 _ (HeckeWeil.Money.payLeft _ _ _ qq1495 _ qq1794)
     let qq1796 := HeckeWeil.Money.scale 29115688054766316 1 + (HeckeWeil.Money.scale 42010498128630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 720000000000 (Real.log 1)) + qq1495
     have qq1797 := HeckeWeil.Money.payScale 20000030000 4 (qq1783 + qq1538) (qq1796 + qq1781 + qq1538) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1538 _ qq1795)
     have qq1798 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1797 (@HeckeWeil.Money.payRight 20000030000 qq1538 qq1491 _ qq462 qq1528)
     have qq1800 := HeckeWeil.Money.payLeaf 42009538128630000 960000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1801 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 720000000000 (Real.log 1)) _ qq1800
     have qq1802 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 29115688054766316 1) _ qq1801
     let qq1803 := qq1780 + qq1476
     have qq1804 := HeckeWeil.Money.payLeft _ _ _ qq1803 _ (HeckeWeil.Money.payLeft _ _ _ qq1495 _ qq1802)
     have qq1805 := HeckeWeil.Money.payScale 480000000000 2 (qq1496 + qq1803 + qq1491) (qq1796 + qq1803 + qq1491) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1491 _ qq1804)
     have qq1806 := HeckeWeil.Money.payRight _ _ _ qq1472 _ (@HeckeWeil.Money.payLeft 480000000000 qq1473 _ qq1474 qq42 (@HeckeWeil.Money.payLeaf 480000000000 480000000000 qq42))
     have qq1807 := HeckeWeil.Money.payRight _ _ _ qq1796 _ (HeckeWeil.Money.payRight _ _ _ qq1780 _ qq1806)
     have qq1808 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1805 (HeckeWeil.Money.payLeft _ _ _ qq1491 _ qq1807)
     have qq1809 := HeckeWeil.Money.payRight _ _ _ qq1496 _ (@HeckeWeil.Money.payLeft 480000000000 qq1780 _ qq1476 qq20 (@HeckeWeil.Money.payLeft 480000000000 qq629 _ qq1470 qq20 (@HeckeWeil.Money.payLeaf 0 480000000000 qq20)))
     have qq1815 := fun (qq1433 : qq20 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq452) (qq1434 : qq447 ≤ HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq28) (qq1435 : qq540 < qq20)
       (qq1436 : qq533 < qq534) (qq1437 : qq534 ≤ qq535) (qq1438 : qq39 = qq536) (qq1439 : qq537 = qq538) (qq1440 : qq28 = qq539) (qq1441 : qq446 = qq448) (qq1442 : qq449 = qq451) (qq1443 : qq453 = qq454) (qq1444 : qq454 = qq455)
       (qq1445 : qq458 = qq39) (qq1446 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq1447 : Real.log
       (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (qq1448 : Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (qq1449 : Real.log (HeckeWeil.Money.NormLemma.qp 15624 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (qq1450 : Real.log (HeckeWeil.Money.NormLemma.qp 1023 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
       (qq1451 : Real.log (HeckeWeil.Money.NormLemma.qp 15999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1023 0)) (qq1452 : HeckeWeil.Money.scale 10000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq1453 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq1454 : Real.log 1 = 0)
       (qq1455 : qq462 = qq464) (qq1456 : qq463 = qq465) (qq1457 : qq25 = qq466) (qq1458 : qq22 = qq467) (qq1459 : qq20 = qq468) (qq1460 : qq30 = qq469) => have qq1500 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1497 qq1499
       (HeckeWeil.Money.flipEq _ _ qq1460) :); have qq1502 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq1491 _ qq1501) (@HeckeWeil.Money.payNeg 439999940000 _ _ qq30
       (@HeckeWeil.Money.payLeft 439999940000 _ _ qq1491 qq30 (@HeckeWeil.Money.payLeft 439999940000 qq1494 _ _ qq30 qq1498))) (HeckeWeil.Money.weakenEq _ _ qq1459) :); have qq1512 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1506 qq1511
       (HeckeWeil.Money.weakenEq _ _ qq1458) :); have qq1513 := (HeckeWeil.Money.stepLL _ _ _ qq1500 (HeckeWeil.Money.stepLL _ _ _ qq1502 qq1512) :); have qq1516 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payNeg 240000000000 _ _ qq22 (@HeckeWeil.Money.payLeft 240000000000 _ _ qq1491 qq22 (@HeckeWeil.Money.payRight 240000000000 qq1508 _ qq1510 qq22 qq1505))) qq1515 (HeckeWeil.Money.flipEq _ _ qq1457) :);
       have qq1527 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1524 qq1526 (HeckeWeil.Money.flipEq _ _ qq1456) :); have qq1530 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1529 (@HeckeWeil.Money.payNeg 20000030000 _ _ qq463
       (@HeckeWeil.Money.payLeft 20000030000 _ _ _ qq463 (HeckeWeil.Money.payRight _ _ _ qq1523 _ qq1525))) (HeckeWeil.Money.weakenEq _ _ qq1455) :); have qq1539 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ qq1538 _ qq1534) (@HeckeWeil.Money.payZero 240000000000 _) (HeckeWeil.Money.weakenEq _ _ qq1454) :); have qq1540 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq1516 qq1527)
       (HeckeWeil.Money.stepLL _ _ _ qq1530 qq1539) :); have qq1555 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1552 qq1554 (@HeckeWeil.Money.flipEq _ _ qq1451) :); have qq1568 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1567
       (@HeckeWeil.Money.payRight 240000000000 qq1546 _ qq1561 _ (@HeckeWeil.Money.payRight 240000000000 _ _ qq1537 _ (@HeckeWeil.Money.payRight 240000000000 _ _ qq1545 _ qq1550))) (@HeckeWeil.Money.flipEq _ _ qq1450) :);
       have qq1581 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1578 qq1580 (@HeckeWeil.Money.flipEq _ _ qq1449) :); have qq1582 := (HeckeWeil.Money.stepLL _ _ _ qq1555 (HeckeWeil.Money.stepLL _ _ _ qq1568 qq1581) :);
       have qq1597 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1594 (HeckeWeil.Money.payRight _ _ _ qq1587 _ qq1596) (@HeckeWeil.Money.flipEq _ _ qq1448) :); have qq1614 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1600 qq1613
       (@HeckeWeil.Money.weakenEq _ _ qq1447) :); have qq1625 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq1606 _ qq1612) qq1624 (@HeckeWeil.Money.weakenEq _ _ qq1446) :);
       have qq1638 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1629 qq1637 (HeckeWeil.Money.flipEq _ _ qq1445) :); have qq1639 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq1597 qq1614)
       (HeckeWeil.Money.stepLL _ _ _ qq1625 qq1638) :); have qq1640 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq1513 qq1540) (HeckeWeil.Money.stepLL _ _ _ qq1582 qq1639) :);
       have qq1654 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1642 qq1653 (HeckeWeil.Money.weakenEq _ _ qq1444) :); have qq1662 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1659 qq1661 (HeckeWeil.Money.weakenEq _ _ qq1443) :);
       have qq1671 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq1651 _ qq1664) qq1670 (HeckeWeil.Money.weakenEq _ _ qq1442) :); have qq1672 := (HeckeWeil.Money.stepLL _ _ _ qq1654
       (HeckeWeil.Money.stepLL _ _ _ qq1662 qq1671) :); have qq1678 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1669 qq1677 (HeckeWeil.Money.weakenEq _ _ qq1441) :); have qq1693 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1683 qq1692
       (HeckeWeil.Money.weakenEq _ _ qq1440) :); have qq1707 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1700 qq1706 (HeckeWeil.Money.weakenEq _ _ qq1439) :); have qq1715 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1713
       (HeckeWeil.Money.payLeft _ _ _ qq1698 _ qq1714) (HeckeWeil.Money.flipEq _ _ qq1438) :); have qq1716 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq1678 qq1693) (HeckeWeil.Money.stepLL _ _ _ qq1707 qq1715) :);
       have qq1729 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1722 qq1728 qq1453 :); have qq1740 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1735 qq1739 qq1452 :); have qq1748 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1743 qq1747 qq1437 :);
       have qq1761 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1759 qq1760 qq1436 :); have qq1762 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ qq1729 qq1740) (HeckeWeil.Money.stepLT _ _ _ qq1748 qq1761) :);
       have qq1774 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1764 qq1773 qq1434 :); have qq1789 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq1769 _ qq1776) qq1788 qq1433 :);
       have qq1810 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1808 (HeckeWeil.Money.payLeft _ _ _ qq1491 _ qq1809) qq1435 :); have qq1814 := (fun (qq1461 : qq450 ≤ qq543) => have qq1799 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ qq1783 _ qq1791) qq1798 qq1461 :); have qq1811 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq1774 qq1789) (HeckeWeil.Money.stepLT _ _ _ qq1799 qq1810) :);
       have qq1812 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq1672 qq1716) (HeckeWeil.Money.stepTT _ _ _ qq1762 qq1811) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq1640 qq1812) :) :);
       (HeckeWeil.Money.refuteLe _ _ qq1814 :)
     let qq1824 := HeckeWeil.Money.scale 2 qq359
     let qq1825 := qq1824 + qq546
     let qq1826 := HeckeWeil.Money.scale 2 qq361
     let qq1827 := qq1826 + HeckeWeil.Money.scale 2 qq362
     let qq1828 := qq1825 + qq1827
     have qq1829 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq3) _ (HeckeWeil.Money.payLeaf 0 2 qq358)
     have qq1830 := HeckeWeil.Money.payLeft _ _ _ qq1828 _ (HeckeWeil.Money.payRight _ _ _ qq545 _ qq1829)
     let qq1831 := HeckeWeil.Money.scale 18 qq357
     have qq1832 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq358) _ (HeckeWeil.Money.payLeaf 4 2 qq3)
     have qq1833 := HeckeWeil.Money.payLeft _ _ _ qq1828 _ (HeckeWeil.Money.payRight _ _ _ qq1831 _ qq1832)
     have qq1834 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ qq1828 qq357 (@HeckeWeil.Money.payLeft 2 qq545 _ _ qq357 (@HeckeWeil.Money.payLeaf 16 2 qq357))) qq1833
     have qq1836 := HeckeWeil.Money.payRight _ _ _ (qq1831 + (HeckeWeil.Money.scale 6 qq3 + HeckeWeil.Money.scale 0 qq358)) _ (@HeckeWeil.Money.payLeft 2 _ qq1825 qq1827 qq359 (@HeckeWeil.Money.payLeft 2 _ qq1824 qq546 qq359
       (@HeckeWeil.Money.payLeaf 0 2 qq359)))
     let qq1837 := HeckeWeil.Money.scale 0 qq359 + qq546 + qq1827
     let qq1838 := HeckeWeil.Money.scale 2 qq358
     have qq1839 := HeckeWeil.Money.payLeft _ _ _ qq1838 _ (HeckeWeil.Money.payLeaf 6 2 qq3)
     have qq1840 := HeckeWeil.Money.payLeft _ _ _ qq1837 _ (HeckeWeil.Money.payRight _ _ _ qq1831 _ qq1839)
     have qq1841 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ _ qq358 (@HeckeWeil.Money.payRight 2 _ _ qq1831 qq358 (@HeckeWeil.Money.payRight 2 _ _ _ qq358 (HeckeWeil.Money.payLeaf 0 2 qq358)))) qq1840
     let qq1843 := qq1831 + (HeckeWeil.Money.scale 8 qq3 + qq1838)
     have qq1844 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 qq362) _ (HeckeWeil.Money.payLeaf 0 2 qq361)
     have qq1845 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq359 + qq546) _ qq1844
     have qq1846 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq361 + HeckeWeil.Money.scale 2 qq362) _ (@HeckeWeil.Money.payLeft 2 _ qq1824 qq546 qq359 (@HeckeWeil.Money.payLeaf 0 2 qq359))
     have qq1847 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq361 + HeckeWeil.Money.scale 2 qq362) _ (@HeckeWeil.Money.payRight 2 qq546 _ qq1824 qq360 (@HeckeWeil.Money.payLeaf 4 2 qq360))
     have qq1848 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq1843 _ qq1846) (HeckeWeil.Money.payRight _ _ _ qq1843 _ qq1847)
     have qq1850 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq361) _ (HeckeWeil.Money.payLeaf 0 2 qq362)
     have qq1851 := HeckeWeil.Money.payRight _ _ _ (qq1824 + HeckeWeil.Money.scale 6 qq360) _ qq1850
     have qq1852 := HeckeWeil.Money.payLeft _ _ _ (qq1826 + HeckeWeil.Money.scale 0 qq362) _ (@HeckeWeil.Money.payRight 2 _ _ qq1824 qq360 (@HeckeWeil.Money.payLeaf 6 2 qq360))
     have qq1853 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ qq1843 qq361 (@HeckeWeil.Money.payRight 2 _ _ _ qq361 (@HeckeWeil.Money.payLeft 2 _ qq1826 _ qq361 (HeckeWeil.Money.payLeaf 0 2 qq361))))
       (HeckeWeil.Money.payRight _ _ _ qq1843 _ qq1852)
     let qq1856 := qq1824 + HeckeWeil.Money.scale 8 qq360
     let qq1857 := qq1856 + (qq1826 + HeckeWeil.Money.scale 0 qq362)
     have qq1858 := HeckeWeil.Money.payLeft _ _ _ qq1857 _ (@HeckeWeil.Money.payRight 4 _ _ qq1831 qq3 (@HeckeWeil.Money.payLeft 4 _ _ qq1838 qq3 (@HeckeWeil.Money.payLeaf 4 4 qq3)))
     let qq1860 := HeckeWeil.Money.scale 4 qq3 + qq1838
     have qq1861 := HeckeWeil.Money.payZero 10 (HeckeWeil.Money.scale 22 qq357 + qq1860 + qq1857)
     have qq1862 := HeckeWeil.Money.payLeft _ _ _ qq1857 _ (@HeckeWeil.Money.payLeft 10 _ _ qq1860 qq357 (@HeckeWeil.Money.payLeaf 22 10 qq357))
     let qq1864 := qq545 + qq1860
     have qq1865 := HeckeWeil.Money.payScale 1 16 (qq1864 + qq1857) (HeckeWeil.Money.scale 32 qq357 + qq1860 + qq1857) qq357 (@HeckeWeil.Money.payLeft 16 _ _ qq1857 qq357 (@HeckeWeil.Money.payLeft 16 qq545 _ qq1860 qq357
       (@HeckeWeil.Money.payLeaf 16 16 qq357)))
     have qq1866 := HeckeWeil.Money.payRight _ _ _ qq1864 _ (@HeckeWeil.Money.payRight 1 _ _ qq1856 qq362 (@HeckeWeil.Money.payRight 1 _ _ qq1826 qq362 (@HeckeWeil.Money.payLeaf 0 1 qq362)))
     let qq1868 := qq1826 + HeckeWeil.Money.scale 1 qq362
     have qq1869 := HeckeWeil.Money.payLeft _ _ _ qq1868 _ (@HeckeWeil.Money.payRight 4 qq546 _ qq1824 qq360 (@HeckeWeil.Money.payLeaf 4 4 qq360))
     have qq1870 := HeckeWeil.Money.payScale 1 4 (qq1864 + (qq1825 + qq1868)) (qq1864 + (qq1856 + qq1868)) qq360 (HeckeWeil.Money.payRight _ _ _ qq1864 _ qq1869)
     have qq1871 := HeckeWeil.Money.payRight _ _ _ qq1825 _ (@HeckeWeil.Money.payRight 1 _ _ qq1826 qq362 (@HeckeWeil.Money.payLeaf 1 1 qq362))
     have qq1876 := fun (qq1816 : qq358 = qq358) (qq1817 : qq359 = qq359) (qq1818 : qq361 = qq361) (qq1819 : qq362 = qq362) (qq1820 : qq3 ≤ qq357) (qq1821 : 0 < qq357) (qq1822 : qq545 < qq362) =>
       have qq1835 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1830 qq1834 (HeckeWeil.Money.weakenEq _ _ qq1816) :); have qq1842 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1836 qq1841 (HeckeWeil.Money.weakenEq _ _ qq1817) :);
       have qq1849 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq1843 _ qq1845) qq1848 (HeckeWeil.Money.weakenEq _ _ qq1818) :); have qq1854 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ qq1843 _ qq1851) qq1853 (HeckeWeil.Money.weakenEq _ _ qq1819) :); have qq1855 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq1835 qq1842)
       (HeckeWeil.Money.stepLL _ _ _ qq1849 qq1854) :); have qq1859 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1858 (@HeckeWeil.Money.payLeft 4 _ _ qq1857 qq357 (@HeckeWeil.Money.payLeft 4 qq1831 _ _ qq357
       (@HeckeWeil.Money.payLeaf 18 4 qq357))) qq1820 :); have qq1863 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1861 qq1862 qq1821 :); have qq1867 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1865 qq1866 qq1822 :); have qq1875 := (fun
       (qq1823 : qq546 < qq362) => have qq1872 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1870 (HeckeWeil.Money.payRight _ _ _ qq1864 _ qq1871) qq1823 :); have qq1873 := (HeckeWeil.Money.stepTT _ _ _
       (HeckeWeil.Money.stepLT _ _ _ qq1859 qq1863) (HeckeWeil.Money.stepTT _ _ _ qq1867 qq1872) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq1855 qq1873) :) :); (HeckeWeil.Money.refuteLt _ _ qq1875 :)
     have qq1877 := HeckeWeil.Money.protectCut _ qq926 (HeckeWeil.Money.protectCut _ qq934) (HeckeWeil.Money.protectCut _ qq967) (HeckeWeil.Money.protectCut _ qq1007) (HeckeWeil.Money.protectCut _ qq1038)
       (HeckeWeil.Money.protectCut _ qq1048) (HeckeWeil.Money.protectCut _ qq1397) (HeckeWeil.Money.protectCut _ qq1432) (HeckeWeil.Money.protectCut _ qq1815) (HeckeWeil.Money.protectCut _ qq1876)
     have qq1878 := HeckeWeil.Money.DB.evenPos _ 70 (HeckeWeil.Money.protectCut _ qq263 qq285)
     have qq1879 := HeckeWeil.Money.stepTL _ _ _ qq279 (HeckeWeil.Money.flipEq _ _ qq282)
     have qq1880 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq15 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
       (@HeckeWeil.Money.NormLemma.co₂ _ qq15 qq15 _ _ (HeckeWeil.Money.NormLemma.rr qq15) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat qq15 99))
     have qq1881 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq1880 (HeckeWeil.Money.NormLemma.rr (P u))
     have qq1882 := HeckeWeil.Money.Translate.yes _ _ qq1881 (@And.left _ _ (@P_bounds u))
     have qq1883 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq1879) qq1882
     have qq1884 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 44) (HeckeWeil.Money.NormLemma.qp_nat 1999)
     have qq1885 := HeckeWeil.Money.NormLemma.qp_mul 44 0 1999 0 89999 0 rfl
     have qq1886 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 45 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 45 A) (HeckeWeil.Money.NormLemma.tr _ _ _ qq1884 qq1885)
     have qq1887 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) qq1886
     have qq1888 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1887 (HeckeWeil.Money.NormLemma.rpnat (P u) 89999)
     have qq1889 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (45 * A)) qq1888
     have qq1890 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq1889 (HeckeWeil.Money.NormLemma.rr qq4)
     have qq1891 := HeckeWeil.Money.Translate.yes _ _ qq1890 (@And.left _ _ (@rows_boundsV u))
     have qq1892 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 90000 qq1883) qq1891
     have qq1893 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr qq405 _ qq17 (@HeckeWeil.Money.NormLemma.co₂ _ qq16 qq16 _ _ (@HeckeWeil.Money.NormLemma.rr qq16) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm qq16 _)) (HeckeWeil.Money.NormLemma.qp_nat 69)
     have qq1894 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1893 (HeckeWeil.Money.NormLemma.rpnat qq17 69)
     have qq1895 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq405 (Nat.cast (OfNat.ofNat (nat_lit 70)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 70) qq1894
     have qq1896 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq1895
     have qq1897 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1896 (HeckeWeil.Money.NormLemma.ticomm qq4 qq438)
     have qq1898 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq1897 (HeckeWeil.Money.NormLemma.rr qq5)
     have qq1899 := HeckeWeil.Money.Translate.yes _ _ qq1898 (@And.left _ _ (@cells_boundsV u))
     have qq1900 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.mulPP _ _ qq1878 qq1892) qq1899
     have qq1901 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq5) qq1900
     have qq1902 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq1901 qq1892)
     have qq1903 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq1878 qq1892)
     have qq1909 := fun (qq1904 : qq363 = qq363) => have qq1908 := (fun (qq1905 : qq363 < qq437) => have qq1906 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ qq941 qq363 (@HeckeWeil.Money.payLeaf 1 1 qq363))
       (@HeckeWeil.Money.payScale 1 2 _ _ qq17 (@HeckeWeil.Money.payLeft 2 qq941 qq437 _ qq17 (@HeckeWeil.Money.payLeaf 0 2 qq17))) qq1905 :); have qq1907 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq363 qq363
       (@HeckeWeil.Money.payPlus 1 _ _ _ qq17 qq17 (@HeckeWeil.Money.payLeft 1 qq941 qq470 _ qq17 (HeckeWeil.Money.payLeaf 0 1 qq17)) (@HeckeWeil.Money.payLeft 1 qq470 qq437 _ qq17 (HeckeWeil.Money.payLeaf 1 1 qq17)))
       (@HeckeWeil.Money.payRight 1 _ _ qq941 qq363 (@HeckeWeil.Money.payLeaf 1 1 qq363)) (@HeckeWeil.Money.flipEq qq363 qq363 qq1904)) qq1906 :); (HeckeWeil.Money.crash _ qq1907 :) :); (HeckeWeil.Money.refuteLt _ _ qq1908 :)
     have qq1910 := HeckeWeil.Money.protectCut _ qq1909 (HeckeWeil.Money.NormLemma.rr qq363)
     have qq1911 := HeckeWeil.Money.Bridge.pay _ qq437 _ (@HeckeWeil.Money.Bridge.dyadic _ qq17 qq28 (@HeckeWeil.Money.Bridge.right qq17) 1) _ _ _ (HeckeWeil.Money.Bridge.right qq363) (HeckeWeil.Money.protectCut _ qq263 qq285) qq1910
     have qq1912 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq1911 qq1911)
     have qq1919 := fun (qq1913 : qq363 = qq363) => have qq1915 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ qq437 qq363 (HeckeWeil.Money.payLeaf 0 1 qq363)) (@HeckeWeil.Money.payPlus 1 _ _ _ qq17 qq17
       (@HeckeWeil.Money.payLeft 1 qq437 _ _ qq17 (@HeckeWeil.Money.payLeaf 2 1 qq17)) (@HeckeWeil.Money.payLeft 1 _ _ _ qq17 (@HeckeWeil.Money.payLeaf 3 1 qq17))) (HeckeWeil.Money.weakenEq _ _ qq1913) :); have qq1918 := (fun
       (qq1914 : qq437 < qq363) => have qq1916 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ qq17 (@HeckeWeil.Money.payLeft 2 qq437 _ _ qq17 (@HeckeWeil.Money.payLeaf 2 2 qq17)))
       (@HeckeWeil.Money.payRight 1 _ _ qq437 qq363 (HeckeWeil.Money.payLeaf 0 1 qq363)) qq1914 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq1915 qq1916) :) :); (HeckeWeil.Money.refuteLt _ _ qq1918 :)
     have qq1920 := HeckeWeil.Money.protectCut _ qq1919 (HeckeWeil.Money.NormLemma.rr qq363)
     have qq1921 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq1879) qq1882
     have qq1922 := HeckeWeil.Money.DB.logPosLe _ _ qq1879 (HeckeWeil.Money.weakenEq _ _ qq282)
     have qq1923 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
     have qq1924 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
     have qq1925 := HeckeWeil.Money.LogConst.splitLog 15624 624 1 24 rfl
     have qq1926 := HeckeWeil.Money.LogConst.splitLog 1023 1 10 0 rfl
     have qq1927 := HeckeWeil.Money.LogConst.splitLog 15999999 15624 1 1023 rfl
     have qq1928 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1000001) ((10 ^ 6 : ℝ) :)
     have qq1929 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
     have qq1930 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
     have qq1931 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
     have qq1932 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1929 (HeckeWeil.Money.NormLemma.tr _ _ _ qq1930 qq1931)
     have qq1933 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) qq1932
     have qq1934 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq1933) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
     have qq1935 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1000000) qq1934
     have qq1936 := HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
     have qq1937 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1928 (HeckeWeil.Money.NormLemma.tr _ _ _ qq1935 qq1936)
     have qq1938 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1000001 6) qq1937
     have qq1939 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr qq405 _ qq17 (@HeckeWeil.Money.NormLemma.co₂ _ qq16 qq16 _ _ (@HeckeWeil.Money.NormLemma.rr qq16) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm qq16 _)) qq1938
     have qq1940 := HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (L u) 1.000001) _ _ (HeckeWeil.Money.NormLemma.rr qq457) qq1939
     have qq1941 := HeckeWeil.Money.Translate.yes _ _ qq1940 (@And.right _ _ (@P_bounds u))
     have qq1942 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     let qq1949 := qq44 + qq333 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq1950 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637334920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq34 _ qq105)
     have qq1951 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1950
     have qq1952 := HeckeWeil.Money.payLeft _ _ _ qq1949 _ (HeckeWeil.Money.payLeft _ _ _ qq343 _ qq1951)
     have qq1953 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637334920000 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1954 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq35 _ qq1953)
     have qq1955 := HeckeWeil.Money.payLeft _ _ _ qq1949 _ (HeckeWeil.Money.payLeft _ _ _ qq343 _ qq1954)
     let qq1956 := HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637416840000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq35) + qq343
     have qq1957 := HeckeWeil.Money.payScale 40960000 2 (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637334920000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq35) + qq343 + qq1949) (qq1956 + qq1949) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq1955
     have qq1958 := HeckeWeil.Money.payRight _ _ _ qq44 _ (HeckeWeil.Money.payLeft _ _ _ qq49 _ qq212)
     have qq1959 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ qq1958
     have qq1960 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1957 (HeckeWeil.Money.payRight _ _ _ qq1956 _ qq1959)
     have qq1966 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
     have qq1970 := fun (qq1961 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq1962 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq1964 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq1961 :);
       have qq1965 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
       (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq1962 :); have qq1969 := (fun (qq1963 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
       have qq1967 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq1966 qq1963 :);
       have qq1968 := (HeckeWeil.Money.stepTT _ _ _ qq1964 (HeckeWeil.Money.stepTT _ _ _ qq1965 qq1967) :); (HeckeWeil.Money.crash _ qq1968 :) :); (HeckeWeil.Money.refuteLt _ _ qq1969 :)
     have qq1971 := HeckeWeil.Money.protectCut _ qq1970 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have qq1972 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.Bridge.dyadic _ _ _ qq864 2) HeckeWeil.Money.DB.onePos qq1971
     have qq1973 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq1952 qq1960 qq1972
     let qq1974 := qq1956 + qq52
     have qq1975 := HeckeWeil.Money.payScale 5000 4096 qq1974 (qq1956 + (qq51 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 624 0))) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1023 0)) + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) (@HeckeWeil.Money.payRight 20480000 qq52 _ qq1956 _ (@HeckeWeil.Money.payRight 20480000 _ _ qq51 _ (@HeckeWeil.Money.payRight 20480000 _ _ _ _ qq150)))
     have qq1976 := HeckeWeil.Money.payLeaf 4095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997637416840000 95110000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1977 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998362266496796 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq35 _ qq1976)
     have qq1978 := HeckeWeil.Money.payLeft _ _ _ qq52 _ (HeckeWeil.Money.payLeft _ _ _ qq343 _ qq1977)
     have qq1979 := HeckeWeil.Money.payScale 5000 19022 qq1974 (qq37 + qq343 + qq52) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq1978
     have qq1980 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq1975 qq1979 qq1923
     have qq1984 := fun (qq13 : ¬qq14 ≤ torStepV u) => have qq435 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq434 qq13) :); have qq1943 := (HeckeWeil.Money.protectCut _ qq526 qq1877 qq1902
       (@HeckeWeil.Money.DB.logPosLe _ qq5 (HeckeWeil.Money.DB.mulPP _ _ qq1878 qq1892) qq1899) qq1903 qq1912 (HeckeWeil.Money.DB.mulPP _ _ qq1911 qq1911) qq1911 qq1920 qq284 qq1921 (HeckeWeil.Money.DB.sqrtLog _ qq208) qq1922
       (HeckeWeil.Money.DB.rpLog _ _ _ qq277 qq278) (@HeckeWeil.Money.DB.logPosLe _ qq45 (@Real.exp_pos _) qq238) qq239 qq1923 qq1924 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl)
       (HeckeWeil.Money.LogConst.splitLog 624 24 2 0 rfl) qq1925 qq1926 qq1927 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one qq1941 (@HeckeWeil.Money.Translate.yes _ _
       (@HeckeWeil.Money.Translate.r_le qq3 _ qq3 qq357 (HeckeWeil.Money.NormLemma.rr qq3) qq415) (@tor_fractureV u k C hk' hC)) qq435 (HeckeWeil.Money.DB.powLog qq15 100) (@Real.log_exp _) qq1942 (HeckeWeil.Money.DB.powLog qq17 70)
       (HeckeWeil.Money.NormLemma.rr qq370) (HeckeWeil.Money.NormLemma.rr qq368) (HeckeWeil.Money.NormLemma.rr qq363) (HeckeWeil.Money.NormLemma.rr qq362) (HeckeWeil.Money.NormLemma.rr qq361) (Real.log_inv qq5)
       (HeckeWeil.Money.NormLemma.rr qq359) (HeckeWeil.Money.NormLemma.rr qq358) (Real.log_inv qq356) (HeckeWeil.Money.DB.powLog qq17 30) (Real.log_inv qq21) (HeckeWeil.Money.DB.powLog qq17 6) (Real.log_inv qq18)
       (HeckeWeil.Money.DB.powLog qq17 2) (HeckeWeil.Money.DB.mulScale 99 0 qq16) HeckeWeil.Money.DB.onePos :); have qq1944 := (HeckeWeil.Money.DB.mulBN _ _ qq1943 (HeckeWeil.Money.DB.square qq363) :);
       have qq1945 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 qq365) qq1944 :); have qq1946 := (HeckeWeil.Money.protectCut _ qq401 (HeckeWeil.Money.NormLemma.rr qq368) (HeckeWeil.Money.NormLemma.rr qq370) qq435
       (HeckeWeil.Money.DB.sqrtB _ qq1945) :); have qq1947 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right qq19) _ qq374 _ (@HeckeWeil.Money.Bridge.dyadic _ qq41 qq42
       (@HeckeWeil.Money.Bridge.right qq41) 1) qq354 qq1946 :); have qq1948 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq342 qq352 qq1947 :); have qq1981 := (HeckeWeil.Money.stepTL _ _ _ qq1948 (HeckeWeil.Money.stepLL _ _ _ qq1973 qq1980) :);
       have qq1982 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq242 qq315) (HeckeWeil.Money.stepTT _ _ _ qq339 qq1981) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq184 qq1982) :)
     exact Eq.mpr (_root_.id qq12) (Classical.byContradiction qq1984))

variable (W : WorkshopV D s) {M : Type} (l : LayoutV u M)

def photoV (m : Meter (F t.Cut)) (l : LayoutV u M) := c.imageV m (centerV D.arena l)

omit hm [FlagTheory] in
lemma orbit_centerV : OrbitV (bins_dvdV u) (centerV D.arena l) :=
  (center_orbitV ..).mono (bins_dvdV u)

lemma testF_photoV (β : M → ℤ) (hβ : ∀ i, |β i| ≤ u.r) (x : u.Γ) :
    dist (warp (t.act (W.testF J l β x)) (c.photoV m l))
      (m.act (l.shift (fun i => β i • x)) (c.photoV m l)) ≤ torStepV u := by
  rw [W.testF_eq, photoV, c.act_imageV hm (orbit_centerV l),
    ← funext (layout_posV D.arena l (u.lvl_dvd none) β x)]
  refine c.dist_torV hm J (bins_dvdV u) (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 : ℝ := Nat.cast (Param.r u.base)
                                             let q3 := Real.log q2
                                             let q4 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                             let q5 := HeckeWeil.Money.scale 1 q4
                                             have q6 := HeckeWeil.Money.payScale 1 1 (HeckeWeil.Money.scale 0 q3 + (q5 + HeckeWeil.Money.scale 100 (Real.log 1)))
                                               (HeckeWeil.Money.scale 0 q3 + (HeckeWeil.Money.scale 2 q4 + HeckeWeil.Money.scale 100 (Real.log 1))) q4 (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _
                                               (@HeckeWeil.Money.payLeaf 1 1 _)))
                                             have q7 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q3)
                                             have q8 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 100 _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _))) q6 q7
                                             have q9 := HeckeWeil.Money.payZero 100 (HeckeWeil.Money.scale 0 q3 + (HeckeWeil.Money.scale 2 q4 + HeckeWeil.Money.scale 100 (Real.log 1)))
                                             have q10 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q4) _ (HeckeWeil.Money.payLeaf 100 100 (Real.log 1))
                                             have q11 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q3) _ q10
                                             have q12 := HeckeWeil.Money.payLe _ _ _ _ _ _ q9 q11 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                             let q14 := HeckeWeil.Money.scale 100 q3
                                             let q15 := Real.log (q2 ^ 100)
                                             let q16 := Real.log (P u)
                                             let q19 := P u ^ 200000000
                                             let q20 := Real.log q19
                                             let q21 := q4 ^ 5000
                                             let q22 : ℝ := Nat.cast (R u)
                                             let q23 := q21 * q22
                                             let q24 := HeckeWeil.Money.NormLemma.qp 1 0 * q23
                                             let q25 := Real.log q24
                                             let q29 := Real.log q22
                                             let q31 := Real.log q23
                                             let q32 := Real.log q21
                                             let q38 := q4 ^ HeckeWeil.Money.NormLemma.qp 1000000 999999
                                             let q42 := Real.log q4
                                             let q45 := HeckeWeil.Money.scale 45716483316540000000000 q16 + HeckeWeil.Money.scale 17006620486958489600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                             let q46 := HeckeWeil.Money.scale 2559645081245081600 (Real.log q3)
                                             let q47 := HeckeWeil.Money.scale 2559645081245081600 q42
                                             let q48 := q46 + q47
                                             let q49 := q45 + q48
                                             let q50 := HeckeWeil.Money.scale 4571534040304035491840000 q3
                                             let q51 := HeckeWeil.Money.scale 1142913499645081600 1 + q50
                                             have q52 := HeckeWeil.Money.payLeaf 0 45715340400754530752573 q4
                                             have q53 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 228582416582700 q29) _ q52
                                             have q54 := HeckeWeil.Money.payLeft _ _ _ q49 _ (HeckeWeil.Money.payRight _ _ _ q51 _ q53)
                                             let q55 := HeckeWeil.Money.scale 228582416582700 q32
                                             let q56 := HeckeWeil.Money.scale 2559645081245081600 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q55
                                             let q57 := HeckeWeil.Money.scale 228582416582700 q31
                                             let q58 := q57 + HeckeWeil.Money.scale 228582416582700 q25
                                             let q59 := q56 + q58
                                             let q60 := HeckeWeil.Money.scale 45715340403040354918400 q15
                                             let q61 := HeckeWeil.Money.scale 228582416582700 q20 + q60
                                             let q62 := Real.log q16
                                             let q63 := HeckeWeil.Money.scale 2559645081245081600 q62
                                             let q64 := Real.log q38
                                             let q65 := HeckeWeil.Money.scale 1416731581600000000 q64
                                             let q66 := q65 + HeckeWeil.Money.scale 2559645081245081600 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                             let q67 := q63 + q66
                                             let q68 := q61 + q67
                                             let q69 := q59 + q68
                                             let q70 := HeckeWeil.Money.scale 0 q4
                                             let q71 := q70 + HeckeWeil.Money.scale 228582416582700 q29
                                             let q72 := q51 + q71
                                             let q73 := q72 + q49 + q69
                                             let q74 := HeckeWeil.Money.scale 45715340400754530752573 q4 + HeckeWeil.Money.scale 228582416582700 q29
                                             let q75 := q51 + q74
                                             let q76 := q75 + q49 + q69
                                             have q77 := HeckeWeil.Money.payScale 45715340400754530752573 1 q73 q76 q4 (HeckeWeil.Money.payLeft _ _ _ q69 _ q54)
                                             have q78 := HeckeWeil.Money.payLeft _ _ _ q49 _ (@HeckeWeil.Money.payLeft 4571534040075453075257300 q51 _ q71 q3 (@HeckeWeil.Money.payRight 4571534040075453075257300 q50 _ _ q3
                                               (@HeckeWeil.Money.payLeaf 4571534040304035491840000 4571534040075453075257300 q3)))
                                             let q79 := HeckeWeil.Money.scale 1142913499645081600 1 + HeckeWeil.Money.scale 9143068080379488567097300 q3 + q71
                                             let q80 := q79 + q49
                                             have q81 := HeckeWeil.Money.payScale 45715340400754530752573 100 q73 (q80 + q69) q3 (HeckeWeil.Money.payLeft _ _ _ q69 _ q78)
                                             have q83 := HeckeWeil.Money.payLeft _ _ _ q68 _ (@HeckeWeil.Money.payLeft 228582416582700 _ q56 q58 q32 (@HeckeWeil.Money.payRight 228582416582700 _ q55 _ q32
                                               (@HeckeWeil.Money.payLeaf 0 228582416582700 q32)))
                                             have q84 := HeckeWeil.Money.payRight _ _ _ q79 _ (@HeckeWeil.Money.payRight 1142912082913500000 q48 _ q45 q42 (@HeckeWeil.Money.payRight 1142912082913500000 q47 _ q46 q42
                                               (@HeckeWeil.Money.payLeaf 2559645081245081600 1142912082913500000 q42)))
                                             let q85 := HeckeWeil.Money.scale 0 q32
                                             let q86 := HeckeWeil.Money.scale 2559645081245081600 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q85 + q58
                                             let q87 := q86 + q68
                                             let q88 := q46 + HeckeWeil.Money.scale 3702557164158581600 q42
                                             let q89 := q79 + (q45 + q88) + q87
                                             have q90 := HeckeWeil.Money.payScale 228582416582700 5000 (q80 + q87) q89 q42 (HeckeWeil.Money.payLeft _ _ _ q87 _ q84)
                                             have q92 := HeckeWeil.Money.payRight _ _ _ q79 _ (@HeckeWeil.Money.payLeft 45716483316540000000000 _ q45 q88 q16 (@HeckeWeil.Money.payLeft 45716483316540000000000 _ _ _ q16
                                               (@HeckeWeil.Money.payLeaf 0 45716483316540000000000 q16)))
                                             let q93 := HeckeWeil.Money.scale 0 q16
                                             let q94 := q93 + HeckeWeil.Money.scale 17006620486958489600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q88
                                             let q95 := q79 + q94
                                             have q96 := HeckeWeil.Money.payScale 228582416582700 200000000 (q95 + q87) q89 q16 (HeckeWeil.Money.payLeft _ _ _ q87 _ q92)
                                             have q97 := HeckeWeil.Money.payRight _ _ _ q86 _ (@HeckeWeil.Money.payLeft 228582416582700 q61 _ q67 q20 (@HeckeWeil.Money.payLeft 228582416582700 _ _ q60 q20
                                               (@HeckeWeil.Money.payLeaf 228582416582700 228582416582700 q20)))
                                             have q99 := HeckeWeil.Money.payLeaf 4571534040075453075257300 4571534040304035491840000 q3
                                             have q100 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1142913499645081600 1) _ q99
                                             have q101 := HeckeWeil.Money.payLeft _ _ _ q94 _ (HeckeWeil.Money.payLeft _ _ _ q71 _ q100)
                                             let q102 := HeckeWeil.Money.scale 457164833165400 q20 + q60
                                             let q103 := q86 + (q102 + q67)
                                             let q104 := HeckeWeil.Money.scale 1142913499645081600 1 + HeckeWeil.Money.scale 4571534040075453075257300 q3
                                             let q105 := q104 + q71
                                             let q106 := q105 + q94
                                             have q107 := HeckeWeil.Money.payScale 45715340403040354918400 100 (q106 + q103) (q95 + q103) q3 (HeckeWeil.Money.payLeft _ _ _ q103 _ q101)
                                             have q108 := HeckeWeil.Money.payRight _ _ _ q86 _ (@HeckeWeil.Money.payLeft 45715340403040354918400 q102 _ q67 q15 (@HeckeWeil.Money.payRight 45715340403040354918400 q60 _ _ q15
                                               (@HeckeWeil.Money.payLeaf 45715340403040354918400 45715340403040354918400 q15)))
                                             let q111 := HeckeWeil.Money.scale 457164833165400 q20 + HeckeWeil.Money.scale 91430680806080709836800 q15
                                             let q112 := q111 + q67
                                             have q113 := HeckeWeil.Money.payLeaf 0 2559645081245081600 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                             have q114 := HeckeWeil.Money.payLeft _ _ _ q58 _ (HeckeWeil.Money.payLeft _ _ _ q85 _ q113)
                                             have q115 := HeckeWeil.Money.payRight _ _ _ q106 _ (HeckeWeil.Money.payLeft _ _ _ q112 _ q114)
                                             have q116 := HeckeWeil.Money.payLeaf 17006620486958489600 5119290162490163200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                             have q117 := HeckeWeil.Money.payLeft _ _ _ q88 _ (HeckeWeil.Money.payRight _ _ _ q93 _ q116)
                                             let q118 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q85
                                             let q119 := q118 + q58
                                             let q120 := q119 + q112
                                             have q121 := HeckeWeil.Money.payLeft _ _ _ q120 _ (HeckeWeil.Money.payRight _ _ _ q105 _ q117)
                                             let q122 := q105 + (q93 + HeckeWeil.Money.scale 22125910649448652800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q88)
                                             have q123 := HeckeWeil.Money.payScale 2559645081245081600 2 (q106 + q120) (q122 + q120) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q121
                                             have q124 := HeckeWeil.Money.payRight _ _ _ q111 _ (@HeckeWeil.Money.payRight 2559645081245081600 q66 _ q63 _ (@HeckeWeil.Money.payRight 2559645081245081600 _ _ q65 _
                                               (@HeckeWeil.Money.payLeaf 2559645081245081600 2559645081245081600 _)))
                                             have q125 := HeckeWeil.Money.payRight _ _ _ q122 _ (HeckeWeil.Money.payRight _ _ _ q119 _ q124)
                                             let q127 := q111 + (q63 + (q65 + HeckeWeil.Money.scale 5119290162490163200 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
                                             have q128 := HeckeWeil.Money.payLeft _ _ _ q127 _ (@HeckeWeil.Money.payRight 228582416582700 _ q58 q118 q25 (@HeckeWeil.Money.payRight 228582416582700 _ _ q57 q25
                                               (@HeckeWeil.Money.payLeaf 0 228582416582700 q25)))
                                             have q129 := HeckeWeil.Money.payLeaf 22125910649448652800 228582416582700 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                             have q130 := HeckeWeil.Money.payLeft _ _ _ q88 _ (HeckeWeil.Money.payRight _ _ _ q93 _ q129)
                                             let q131 := q57 + HeckeWeil.Money.scale 0 q25
                                             have q132 := HeckeWeil.Money.payLeft _ _ _ (q118 + q131 + q127) _ (HeckeWeil.Money.payRight _ _ _ q105 _ q130)
                                             have q133 := HeckeWeil.Money.payLeft _ _ _ q127 _ (@HeckeWeil.Money.payRight 228582416582700 q131 _ q118 q31 (@HeckeWeil.Money.payLeft 228582416582700 q57 _ _ q31
                                               (@HeckeWeil.Money.payLeaf 228582416582700 228582416582700 q31)))
                                             let q134 := q93 + HeckeWeil.Money.scale 22126139231865235500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                             let q135 := q134 + q88
                                             let q136 := q105 + q135
                                             have q137 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q132 (HeckeWeil.Money.payRight _ _ _ q136 _ q133)
                                             have q139 := HeckeWeil.Money.payLeft _ _ _ q127 _ (@HeckeWeil.Money.payLeft 228582416582700 q118 _ q131 q32 (@HeckeWeil.Money.payRight 228582416582700 q85 q55 _ q32
                                               (@HeckeWeil.Money.payLeaf 0 228582416582700 q32)))
                                             have q140 := HeckeWeil.Money.payLeft _ _ _ q135 _ (@HeckeWeil.Money.payRight 228582416582700 q71 _ q104 q29 (@HeckeWeil.Money.payRight 228582416582700 _ _ q70 q29
                                               (@HeckeWeil.Money.payLeaf 228582416582700 228582416582700 q29)))
                                             let q141 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q55 + q131
                                             let q142 := q141 + q127
                                             have q143 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q136 _ q139) (HeckeWeil.Money.payLeft _ _ _ q142 _ q140)
                                             have q145 := HeckeWeil.Money.payLeaf 0 1416731581600000000 q64
                                             have q146 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5119290162490163200 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q145
                                             have q147 := HeckeWeil.Money.payRight _ _ _ q111 _ (HeckeWeil.Money.payRight _ _ _ q63 _ q146)
                                             let q148 := q104 + (q70 + HeckeWeil.Money.scale 457164833165400 q29)
                                             let q149 := q148 + q135
                                             have q150 := HeckeWeil.Money.payRight _ _ _ q149 _ (HeckeWeil.Money.payRight _ _ _ q141 _ q147)
                                             let q151 := HeckeWeil.Money.scale 0 q64
                                             let q152 := q111 + (q63 + (q151 + HeckeWeil.Money.scale 5119290162490163200 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
                                             let q153 := q141 + q152
                                             let q154 := q149 + q153
                                             have q155 := HeckeWeil.Money.payScale 1416731581600 1000000 q154 (q149 + q142) q64 q150
                                             have q156 := HeckeWeil.Money.payRight _ _ _ q148 _ (@HeckeWeil.Money.payRight 1416732998331581600 q88 _ q134 q42 (@HeckeWeil.Money.payRight 1416732998331581600 _ _ q46 q42
                                               (@HeckeWeil.Money.payLeaf 3702557164158581600 1416732998331581600 q42)))
                                             have q157 := HeckeWeil.Money.payScale 1416731581600 1000001 q154 (q148 + (q134 + (q46 + HeckeWeil.Money.scale 5119290162490163200 q42)) + q153) q42 (HeckeWeil.Money.payLeft _ _ _ q153 _ q156)
                                             have q159 := HeckeWeil.Money.payRight _ _ _ q148 _ (@HeckeWeil.Money.payRight 2559645081245081600 q48 _ q134 q42 (@HeckeWeil.Money.payRight 2559645081245081600 q47 _ q46 q42
                                               (@HeckeWeil.Money.payLeaf 2559645081245081600 2559645081245081600 q42)))
                                             have q160 := HeckeWeil.Money.payRight _ _ _ (q148 + (q134 + q48)) _ (@HeckeWeil.Money.payLeft 2559645081245081600 q141 _ q152 _ (@HeckeWeil.Money.payLeft 2559645081245081600 _ q56 q131 _
                                               (@HeckeWeil.Money.payLeft 2559645081245081600 _ _ q55 _ q113)))
                                             have q161 := HeckeWeil.Money.payRight _ _ _ q148 _ (@HeckeWeil.Money.payRight 2559645081245081600 q48 _ q134 _ (@HeckeWeil.Money.payLeft 2559645081245081600 q46 _ q47 _
                                               (@HeckeWeil.Money.payLeaf 2559645081245081600 2559645081245081600 _)))
                                             let q162 := q56 + q131
                                             let q163 := q162 + q152
                                             have q164 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q160 (HeckeWeil.Money.payLeft _ _ _ q163 _ q161)
                                             have q170 := fun (q165 : 0 < q21) (q166 : 0 ≤ q4) => have q169 := (fun (q167 : q4 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 4999 q166 q167) q165 :);
                                               (HeckeWeil.Money.refuteLe _ _ q169 :)
                                             have q175 := HeckeWeil.Money.payLeaf 2559645081245081600 2559645081245081600 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                             have q176 := HeckeWeil.Money.payRight _ _ _ q63 _ (HeckeWeil.Money.payRight _ _ _ q151 _ q175)
                                             have q177 := HeckeWeil.Money.payRight _ _ _ q162 _ (HeckeWeil.Money.payRight _ _ _ q111 _ q176)
                                             let q178 := HeckeWeil.Money.scale 5119290162490163200 (Real.log q3) + q47
                                             let q179 := q148 + (q134 + q178)
                                             let q180 := q63 + (q151 + HeckeWeil.Money.scale 2559645081245081600 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))
                                             let q181 := q162 + (q111 + q180)
                                             let q182 := q179 + q181
                                             have q183 := HeckeWeil.Money.payScale 624913349913350 4096 q182 (q179 + q163) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q179 _ q177)
                                             have q184 := HeckeWeil.Money.payRight _ _ _ q148 _ (@HeckeWeil.Money.payLeft 11887101742051743700 q134 _ q178 _ (@HeckeWeil.Money.payRight 11887101742051743700 _ _ q93 _
                                               (@HeckeWeil.Money.payLeaf 22126139231865235500 11887101742051743700 _)))
                                             let q185 := q93 + HeckeWeil.Money.scale 34013240973916979200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q178
                                             have q186 := HeckeWeil.Money.payScale 624913349913350 19022 q182 (q148 + q185 + q181) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q181 _ q184)
                                             have q187 := HeckeWeil.Money.payLeft _ _ _ q185 _ (@HeckeWeil.Money.payRight 228582416582700 q71 _ q104 q29 (@HeckeWeil.Money.payRight 228582416582700 _ _ q70 q29
                                               (@HeckeWeil.Money.payLeaf 228582416582700 228582416582700 q29)))
                                             have q188 := HeckeWeil.Money.payLeaf 4571534040075453075257300 228582416582700 q3
                                             have q189 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1142913499645081600 1) _ q188
                                             have q190 := HeckeWeil.Money.payLeft _ _ _ q185 _ (HeckeWeil.Money.payLeft _ _ _ q71 _ q189)
                                             have q193 := HeckeWeil.Money.payLeaf 45715340403040354918400 45715340403040354918400 q15
                                             have q194 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 457164833165400 q20) _ q193
                                             have q195 := HeckeWeil.Money.payRight _ _ _ q162 _ (HeckeWeil.Money.payLeft _ _ _ q180 _ q194)
                                             have q196 := HeckeWeil.Money.payRight _ _ _ (q72 + q185) _ q195
                                             have q197 := HeckeWeil.Money.payLeaf 0 45715340403040354918400 q16
                                             have q198 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 34013240973916979200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q197
                                             have q199 := HeckeWeil.Money.payRight _ _ _ q72 _ (HeckeWeil.Money.payLeft _ _ _ q178 _ q198)
                                             let q200 := q162 + (q102 + q180)
                                             have q203 := HeckeWeil.Money.payRight _ _ _ q162 _ (@HeckeWeil.Money.payRight 1416731581600000000 _ q180 q102 q62 (@HeckeWeil.Money.payLeft 1416731581600000000 _ q63 _ q62
                                               (@HeckeWeil.Money.payLeaf 1142913499645081600 1416731581600000000 q62)))
                                             let q204 := HeckeWeil.Money.scale 45715340403040354918400 q16 + HeckeWeil.Money.scale 34013240973916979200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                             let q205 := q204 + q178
                                             let q206 := q75 + q205
                                             have q207 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2559645081245081600 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q145
                                             have q208 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1142913499645081600 q62) _ q207
                                             have q209 := HeckeWeil.Money.payRight _ _ _ q162 _ (HeckeWeil.Money.payRight _ _ _ q102 _ q208)
                                             have q214 := fun (q210 : 0 < q4) => have q213 := (fun (q211 : q3 ≤ 0) => have q212 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q3) q211 :);
                                               (HeckeWeil.Money.absurdLe _ _ q212 q210 :) :); (HeckeWeil.Money.refuteLe _ _ q213 :)
                                             have q219 := HeckeWeil.Money.payRight _ _ _ q75 _ (@HeckeWeil.Money.payLeft 15357870487470489600 _ q204 q48 _ (@HeckeWeil.Money.payRight 15357870487470489600 _ _ _ _
                                               (@HeckeWeil.Money.payLeaf 18655370486446489600 15357870487470489600 _)))
                                             let q220 := q162 + (q102 + (HeckeWeil.Money.scale 1142913499645081600 q62 + q66))
                                             let q221 := HeckeWeil.Money.scale 45715340403040354918400 q16 + HeckeWeil.Money.scale 18655370486446489600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q48
                                             let q222 := q75 + q221
                                             have q223 := HeckeWeil.Money.payScale 2559645081245081600 6 (q222 + q220) (q75 + (q204 + q48) + q220) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q220 _ q219)
                                             have q224 := HeckeWeil.Money.payRight _ _ _ q204 _ (@HeckeWeil.Money.payLeft 2559645081245081600 q46 _ q47 _ (@HeckeWeil.Money.payLeaf 2559645081245081600 2559645081245081600 _))
                                             have q225 := HeckeWeil.Money.payLeft _ _ _ q220 _ (HeckeWeil.Money.payRight _ _ _ q75 _ q224)
                                             have q226 := HeckeWeil.Money.payRight _ _ _ q162 _ (@HeckeWeil.Money.payRight 2559645081245081600 _ _ q102 q62 (@HeckeWeil.Money.payLeft 2559645081245081600 _ _ q66 q62
                                               (@HeckeWeil.Money.payLeaf 1142913499645081600 2559645081245081600 q62)))
                                             have q230 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3702558580890163200 q62 + q66) _ (@HeckeWeil.Money.payLeft 228582416582700 _ _ q60 q20
                                               (@HeckeWeil.Money.payLeaf 228582416582700 228582416582700 q20))
                                             have q231 := HeckeWeil.Money.payRight _ _ _ q222 _ (HeckeWeil.Money.payRight _ _ _ q162 _ q230)
                                             have q232 := HeckeWeil.Money.payRight _ _ _ q56 _ (@HeckeWeil.Money.payRight 228582416582700 _ _ q57 q25 (@HeckeWeil.Money.payLeaf 0 228582416582700 q25))
                                             let q233 := q61 + (HeckeWeil.Money.scale 3702558580890163200 q62 + q66)
                                             have q234 := HeckeWeil.Money.payRight _ _ _ q222 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q232)
                                             have q235 := HeckeWeil.Money.payRight _ _ _ q59 _ (@HeckeWeil.Money.payRight 1142913499645081600 q67 _ q61 q62 (@HeckeWeil.Money.payLeft 1142913499645081600 q63 _ q66 q62
                                               (@HeckeWeil.Money.payLeaf 2559645081245081600 1142913499645081600 q62)))
                                             let q236 := HeckeWeil.Money.scale 0 1 + q50 + q74
                                             let q237 := q236 + q221
                                             have q238 := HeckeWeil.Money.payLeft _ _ _ q221 _ (@HeckeWeil.Money.payLeft 1142913499645081600 _ q51 q74 _ (@HeckeWeil.Money.payLeft 1142913499645081600 _ _ q50 _
                                               (@HeckeWeil.Money.payLeaf 0 1142913499645081600 _)))
                                             let q239 := q59 + q233
                                             have q240 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q237 _ q235) (HeckeWeil.Money.payLeft _ _ _ q239 _ q238)
                                             have q241 := HeckeWeil.Money.payLeaf 18655370486446489600 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                             have q242 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45715340403040354918400 q16) _ q241
                                             have q243 := HeckeWeil.Money.payRight _ _ _ q75 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q242)
                                             let q244 := q222 + q239
                                             have q245 := HeckeWeil.Money.payScale 1142913499645081600 0 q244 q244 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q239 _ q243)
                                             have q246 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q240 (HeckeWeil.Money.payNeg _ _ _ _ q245)
                                             have q247 := HeckeWeil.Money.payScale 1142913499645081600 1 (q237 + q69) q244 (q62 + 1 + -HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q246
                                             have q248 := HeckeWeil.Money.payLeaf 45715340403040354918400 1142913499645081600 q16
                                             have q249 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18655370486446489600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q248
                                             have q250 := HeckeWeil.Money.payRight _ _ _ q236 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q249)
                                             have q253 := HeckeWeil.Money.payRight _ _ _ q236 _ (@HeckeWeil.Money.payLeft 1648749999488000000 q45 _ q48 _ (@HeckeWeil.Money.payRight 1648749999488000000 _ _ _ _
                                               (@HeckeWeil.Money.payLeaf 17006620486958489600 1648749999488000000 _)))
                                             let q254 := q236 + q49 + q69
                                             have q255 := HeckeWeil.Money.payScale 164874999948800 10000 q254 (q236 + (HeckeWeil.Money.scale 45716483316540000000000 q16 + HeckeWeil.Money.scale 18655370486446489600 (Real.log
                                               (HeckeWeil.Money.NormLemma.qp 1 0)) + q48) + q69) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q69 _ q253)
                                             have q256 := HeckeWeil.Money.payLeft _ _ _ q49 _ (@HeckeWeil.Money.payLeft 1142913499645081600 _ q51 q74 _ (@HeckeWeil.Money.payLeft 1142913499645081600 _ _ q50 _
                                               (@HeckeWeil.Money.payLeaf 0 1142913499645081600 _)))
                                             have q257 := HeckeWeil.Money.payScale 164874999948800 6932 q254 q76 1 (HeckeWeil.Money.payLeft _ _ _ q69 _ q256)
                                             have q264 := fun (q13 : q5 = q14 → q15 = q14 → q15 ≤ q16 → 0 < q4 → HeckeWeil.Money.scale 32 q3 ≤ q16) (q17 : q5 = q14 → q15 = q14 → q15 ≤ q16 → 0 < q4 → HeckeWeil.Money.scale 64 q3 < q16)
                                               (q18 : q20 < q25) (q26 : q15 ≤ q16) (q27 : 0 < q21) (q28 : q29 ≤ q3) (q30 : q31 = q32 + q29) (q33 : q25 = Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q31) (q34 : HeckeWeil.Money.scale 4096
                                               (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q35 : Real.log
                                               (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (q36 : HeckeWeil.Money.scale 10000
                                               (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q37 : q16 ≤ q38) (q39 : q15 = q14) (q40 : q20 = HeckeWeil.Money.scale 200000000 q16)
                                               (q41 : q32 = HeckeWeil.Money.scale 5000 q42) (q43 : q5 = q14) => have q82 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q77 q81 (HeckeWeil.Money.weakenEq _ _ q43) :);
                                               have q91 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q80 _ q83) q90 (@HeckeWeil.Money.weakenEq q32 _ q41) :); have q98 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q96
                                               (HeckeWeil.Money.payRight _ _ _ q95 _ q97) (HeckeWeil.Money.flipEq _ _ q40) :); have q109 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q107 (HeckeWeil.Money.payRight _ _ _ q106 _ q108)
                                               (HeckeWeil.Money.flipEq _ _ q39) :); have q110 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q82 q91) (HeckeWeil.Money.stepLL _ _ _ q98 q109) :);
                                               have q126 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q115 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q123 q125) (@HeckeWeil.Money.weakenEq _ _ q35) :); have q138 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                               (HeckeWeil.Money.payRight _ _ _ q122 _ q128) q137 (@HeckeWeil.Money.weakenEq q25 _ q33) :); have q144 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q136 _ q133) q143
                                               (@HeckeWeil.Money.weakenEq q31 _ q30) :); have q191 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q181 _ q187) (HeckeWeil.Money.payLeft _ _ _ q181 _ q190) q28 :);
                                               have q192 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q183 q186 q34) q191 :); have q201 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q196
                                               (HeckeWeil.Money.payLeft _ _ _ q200 _ q199) q26 :); have q263 := (fun (q44 : 0 ≤ q4) => have q158 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q155 q157 (@HeckeWeil.Money.weakenEq _ _
                                               (@HeckeWeil.Money.DB.rpQ q4 1000000 999999 q44)) :); have q171 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q170 q27 q44) :); have q172 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                               (HeckeWeil.Money.payLeft _ _ _ q153 _ q159) q164 (HeckeWeil.Money.weakenEq _ _ q171) :); have q173 := (HeckeWeil.Money.stepLL _ _ _ q144 (HeckeWeil.Money.stepLL _ _ _ q158 q172) :);
                                               have q174 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q126 q138) q173 :); have q202 := (HeckeWeil.Money.stepLT _ _ _ q201
                                               (@HeckeWeil.Money.payLt 45715340400754530752572 _ _ _ _ q4 (@HeckeWeil.Money.payZero 45715340400754530752573 _) (@HeckeWeil.Money.payLeft 45715340400754530752573 _ _ q200 q4
                                               (@HeckeWeil.Money.payLeft 45715340400754530752573 q72 q75 _ q4 (HeckeWeil.Money.payRight _ _ _ q51 _ q53))) (HeckeWeil.Money.protectCut _ q170 q27 q44)) :);
                                               have q215 := (HeckeWeil.Money.protectCut _ q214 (HeckeWeil.Money.protectCut _ q170 q27 q44) :); have q216 := (q13 q43 q39 q26 (HeckeWeil.Money.protectCut _ q170 q27 q44) :);
                                               have q217 := (HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 q3) _ (@HeckeWeil.Money.Bridge.dyadic _ q3 _ (@HeckeWeil.Money.Bridge.right q3) 5) _ _ _
                                               (HeckeWeil.Money.Bridge.right q16) q215 q216 :); have q218 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q206 _ q203) (HeckeWeil.Money.payRight _ _ _ q206 _ q209)
                                               (HeckeWeil.Money.DB.logPosLe _ _ q217 q37) :); have q227 := (q17 q43 q39 q26 (HeckeWeil.Money.protectCut _ q170 q27 q44) :); have q228 := (HeckeWeil.Money.Bridge.cmpLt _
                                               (HeckeWeil.Money.scale 64 q3) _ (@HeckeWeil.Money.Bridge.dyadic _ q3 _ (@HeckeWeil.Money.Bridge.right q3) 6) _ _ _ (HeckeWeil.Money.Bridge.right q16) q215 q227 :);
                                               have q229 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q223 q225) (HeckeWeil.Money.payRight _ _ _ q222 _ q226) q228 :);
                                               have q251 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q16) 0 q217 :); have q252 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q247
                                               (HeckeWeil.Money.payLeft _ _ _ q69 _ q250) q251 :); have q258 := (HeckeWeil.Money.stepLT _ _ _ q252 (HeckeWeil.Money.payLt _ _ _ _ _ _ q255 q257 q36) :);
                                               have q259 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q231 q234 q18) q258 :); have q260 := (HeckeWeil.Money.stepTT _ _ _
                                               (HeckeWeil.Money.stepLT _ _ _ q218 q229) q259 :); have q261 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q192 q202) q260 :); have q262 := (HeckeWeil.Money.stepLT _ _ _
                                               (HeckeWeil.Money.stepLL _ _ _ q110 q174) q261 :); (HeckeWeil.Money.crash _ q262 :) :); (HeckeWeil.Money.refuteLe _ _ q263 :)
                                             let q270 := HeckeWeil.Money.scale 2500 q3
                                             let q271 := HeckeWeil.Money.scale 25 q16 + HeckeWeil.Money.scale 25 q15
                                             let q272 := q270 + q70 + q271
                                             let q273 := HeckeWeil.Money.scale 17 q4
                                             let q274 := q270 + q273 + q271
                                             have q275 := HeckeWeil.Money.payScale 17 1 q272 q274 q4 (@HeckeWeil.Money.payLeft 17 _ _ _ q4 (@HeckeWeil.Money.payRight 17 q70 _ _ q4 (@HeckeWeil.Money.payLeaf 0 17 q4)))
                                             let q276 := HeckeWeil.Money.scale 4200 q3 + q70 + q271
                                             have q277 := HeckeWeil.Money.payScale 17 100 q272 q276 q3 (@HeckeWeil.Money.payLeft 1700 _ _ q271 q3 (@HeckeWeil.Money.payLeft 1700 q270 _ q70 q3 (@HeckeWeil.Money.payLeaf 2500 1700 q3)))
                                             have q279 := HeckeWeil.Money.payScale 25 100 (HeckeWeil.Money.scale 1700 q3 + q70 + q271) q276 q3 (@HeckeWeil.Money.payLeft 2500 _ _ q271 q3 (@HeckeWeil.Money.payLeft 2500 _ _ q70 q3
                                               (@HeckeWeil.Money.payLeaf 1700 2500 q3)))
                                             have q281 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25 q16) _ (HeckeWeil.Money.payLeaf 25 25 q15)
                                             have q282 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1700 q3 + q70) _ q281
                                             have q283 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25 q15) _ (HeckeWeil.Money.payLeaf 25 25 q16)
                                             have q284 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1700 q3 + q70) _ q283
                                             have q285 := HeckeWeil.Money.payZero 17 (HeckeWeil.Money.scale 1700 q3 + q70 + (HeckeWeil.Money.scale 50 q16 + HeckeWeil.Money.scale 25 q15))
                                             have q286 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1700 q3) _ (HeckeWeil.Money.payLeaf 0 17 q4)
                                             have q287 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 50 q16 + HeckeWeil.Money.scale 25 q15) _ q286
                                             have q288 := HeckeWeil.Money.payScale 25 32 (HeckeWeil.Money.scale 1700 q3 + q273 + q271) q274 q3 (@HeckeWeil.Money.payLeft 800 _ _ q271 q3 (@HeckeWeil.Money.payLeft 800 _ q270 q273 q3
                                               (@HeckeWeil.Money.payLeaf 1700 800 q3)))
                                             have q294 := fun (q265 : q5 = q14) (q266 : q15 = q14) (q267 : q15 ≤ q16) (q268 : 0 < q4) => have q278 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q275 q277 (HeckeWeil.Money.weakenEq _ _ q265) :);
                                               have q280 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q279 (@HeckeWeil.Money.payRight 25 q271 _ _ q15 (@HeckeWeil.Money.payRight 25 _ _ _ q15 (@HeckeWeil.Money.payLeaf 25 25 q15)))
                                               (HeckeWeil.Money.flipEq _ _ q266) :); have q293 := (fun (q269 : q16 < HeckeWeil.Money.scale 32 q3) => have q289 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                               (@HeckeWeil.Money.payRight 25 q271 _ _ q16 q283) q288 q269 :); have q290 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q285 q287 q268) q289 :);
                                               have q291 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q282 q284 q267) q290 :); have q292 := (HeckeWeil.Money.stepLT _ _ _
                                               (HeckeWeil.Money.stepLL _ _ _ q278 q280) q291 :); (HeckeWeil.Money.crash _ q292 :) :); (HeckeWeil.Money.refuteLt _ _ q293 :)
                                             let q300 := HeckeWeil.Money.scale 9 q4
                                             let q301 := q270 + q300 + q271
                                             have q302 := HeckeWeil.Money.payScale 9 1 q272 q301 q4 (@HeckeWeil.Money.payLeft 9 _ _ q271 q4 (@HeckeWeil.Money.payRight 9 q70 _ q270 q4 (@HeckeWeil.Money.payLeaf 0 9 q4)))
                                             let q303 := HeckeWeil.Money.scale 3400 q3 + q70 + q271
                                             have q304 := HeckeWeil.Money.payScale 9 100 q272 q303 q3 (@HeckeWeil.Money.payLeft 900 _ _ q271 q3 (@HeckeWeil.Money.payLeft 900 q270 _ q70 q3 (@HeckeWeil.Money.payLeaf 2500 900 q3)))
                                             have q306 := HeckeWeil.Money.payScale 25 100 (HeckeWeil.Money.scale 900 q3 + q70 + q271) q303 q3 (@HeckeWeil.Money.payLeft 2500 _ _ q271 q3 (@HeckeWeil.Money.payLeft 2500 _ _ q70 q3
                                               (@HeckeWeil.Money.payLeaf 900 2500 q3)))
                                             have q308 := HeckeWeil.Money.payZero 9 (HeckeWeil.Money.scale 900 q3 + q70 + (HeckeWeil.Money.scale 50 q16 + HeckeWeil.Money.scale 25 q15))
                                             have q309 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 900 q3) _ (HeckeWeil.Money.payLeaf 0 9 q4)
                                             have q310 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 50 q16 + HeckeWeil.Money.scale 25 q15) _ q309
                                             have q311 := HeckeWeil.Money.payScale 25 64 (HeckeWeil.Money.scale 900 q3 + q300 + q271) q301 q3 (@HeckeWeil.Money.payLeft 1600 _ _ q271 q3 (@HeckeWeil.Money.payLeft 1600 _ q270 q300 q3
                                               (@HeckeWeil.Money.payLeaf 900 1600 q3)))
                                             have q317 := fun (q295 : q5 = q14) (q296 : q15 = q14) (q297 : q15 ≤ q16) (q298 : 0 < q4) => have q305 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q302 q304 (HeckeWeil.Money.weakenEq _ _ q295) :);
                                               have q307 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q306 (@HeckeWeil.Money.payRight 25 q271 _ _ q15 q281) (HeckeWeil.Money.flipEq _ _ q296) :); have q316 := (fun
                                               (q299 : q16 ≤ HeckeWeil.Money.scale 64 q3) => have q312 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 25 q271 _ _ q16 q283) q311 q299 :);
                                               have q313 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q308 q310 q298) q312 :); have q314 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 25 _ _ _ q15 q16
                                               (@HeckeWeil.Money.payRight 25 q271 _ _ q15 q281) (@HeckeWeil.Money.payRight 25 q271 _ _ q16 q283) q297) q313 :); have q315 := (HeckeWeil.Money.stepLT _ _ _
                                               (HeckeWeil.Money.stepLL _ _ _ q305 q307) q314 :); (HeckeWeil.Money.crash _ q315 :) :); (HeckeWeil.Money.refuteLe _ _ q316 :)
                                             have q323 := fun (q318 : 0 < q23) (q319 : 0 ≤ q21) => have q322 := (fun (q320 : q22 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q319 q320) q318 :);
                                               (HeckeWeil.Money.refuteLe _ _ q322 :)
                                             have q328 := fun (q324 : 0 < q24) => have q327 := (fun (q325 : q23 ≤ 0) => have q326 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q23) q325 :);
                                               (HeckeWeil.Money.absurdLe _ _ q326 q324 :) :); (HeckeWeil.Money.refuteLe _ _ q327 :)
                                             have q329 := HeckeWeil.Money.NormLemma.rr (Nat.cast (ParamV.D u))
                                             have q330 := HeckeWeil.Money.NormLemma.rr (Nat.cast (seedGridV u))
                                             have q333 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                                               (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _)) (HeckeWeil.Money.NormLemma.qp_nat 4999)
                                             have q334 := HeckeWeil.Money.NormLemma.tr _ _ _ q333 (HeckeWeil.Money.NormLemma.rpnat q4 4999)
                                             have q335 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q3 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 5000)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 5000) q334
                                             have q336 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q22) q335
                                             have q337 := HeckeWeil.Money.NormLemma.tr _ _ _ q336 (HeckeWeil.Money.NormLemma.ticomm q22 q21)
                                             have q338 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q337
                                             have q339 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q330 q338) (@And.right _ _ (@seedGrid_boundsV u))
                                             have q342 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q22) (HeckeWeil.Money.NormLemma.rr q2)
                                             have q343 := HeckeWeil.Money.Translate.yes _ _ q342 (And.left (@And.right _ _ (@R_bounds u)))
                                             have q345 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q2 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                               (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (HeckeWeil.Money.NormLemma.rr q2) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q2 99))
                                             have q346 := HeckeWeil.Money.Translate.r_le _ _ _ _ q345 (HeckeWeil.Money.NormLemma.rr (P u))
                                             have q347 := HeckeWeil.Money.Translate.yes _ _ q346 (@And.left _ _ (@P_bounds u))
                                             have q353 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q24) _ (HeckeWeil.Money.payLeaf 0 1 q19)
                                             have q354 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast (seedGridV u)) + HeckeWeil.Money.scale 1 (Nat.cast (ParamV.D u))) _ q353
                                             have q355 := HeckeWeil.Money.payLeaf 1 1 (Nat.cast (ParamV.D u))
                                             have q356 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast (seedGridV u))) _ q355
                                             have q357 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q24 + HeckeWeil.Money.scale 0 q19) _ q356
                                             have q360 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q19) _ (HeckeWeil.Money.payLeaf 0 1 q24)
                                             have q361 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Nat.cast (seedGridV u)) + HeckeWeil.Money.scale 1 (Nat.cast (ParamV.D u))) _ q360
                                             have q362 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q24) _ (HeckeWeil.Money.payLeaf 0 1 q19)
                                             have q363 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Nat.cast (seedGridV u)) + HeckeWeil.Money.scale 1 (Nat.cast (ParamV.D u))) _ q362
                                             have q364 := HeckeWeil.Money.payLeaf 1 1 (Nat.cast (seedGridV u))
                                             have q365 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast (ParamV.D u))) _ q364
                                             have q366 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q24 + HeckeWeil.Money.scale 1 q19) _ q365
                                             have q367 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q19) _ (HeckeWeil.Money.payLeaf 0 1 q24)
                                             have q368 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast (seedGridV u)) + HeckeWeil.Money.scale 1 (Nat.cast (ParamV.D u))) _ q367
                                             have q372 := fun (q349 : Nat.cast (ParamV.D u) = q19) (q350 : LT.lt (α := ℝ) (Nat.cast (ParamV.D u)) (Nat.cast (seedGridV u))) (q351 : Nat.cast (seedGridV u) ≤ q24) =>
                                               have q358 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q354 q357 (HeckeWeil.Money.flipEq _ _ q349) :); have q359 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q357 (@HeckeWeil.Money.payLeft 1 _ _ _ _
                                               (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _))) q350 :); have q371 := (fun (q352 : q24 ≤ q19) => have q369 := (HeckeWeil.Money.stepLL _ _ _
                                               (HeckeWeil.Money.payLe _ _ _ _ _ _ q361 q363 q352) (HeckeWeil.Money.payLe _ _ _ _ _ _ q366 q368 q351) :); have q370 := (HeckeWeil.Money.stepTL _ _ _
                                               (HeckeWeil.Money.stepLT _ _ _ q358 q359) q369 :); (HeckeWeil.Money.crash _ q370 :) :); (HeckeWeil.Money.refuteLe _ _ q371 :)
                                             have q373 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) (HeckeWeil.Money.NormLemma.qp_nat 199999999)
                                             have q374 := HeckeWeil.Money.NormLemma.tr _ _ _ q373 (HeckeWeil.Money.NormLemma.rpnat (P u) 199999999)
                                             have q375 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ (HeckeWeil.Money.Translate.rpowN (P u) B) q374
                                             have q376 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.r_eq _ _ _ _ q329 q375) (D_real u)
                                             have q384 := fun (q379 : 0 < q23) (q380 : 0 ≤ q22) => have q383 := (fun (q381 : q21 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q381 q380) q379 :);
                                               (HeckeWeil.Money.refuteLe _ _ q383 :)
                                             have q387 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                                             have q388 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                             have q389 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1000001) ((10 ^ 6 : ℝ) :)
                                             have q390 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
                                             have q391 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
                                             have q392 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
                                             have q393 := HeckeWeil.Money.NormLemma.tr _ _ _ q390 (HeckeWeil.Money.NormLemma.tr _ _ _ q391 q392)
                                             have q394 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q393
                                             have q395 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q394) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
                                             have q396 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1000000) q395
                                             have q397 := HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
                                             have q398 := HeckeWeil.Money.NormLemma.tr _ _ _ q389 (HeckeWeil.Money.NormLemma.tr _ _ _ q396 q397)
                                             have q399 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1000001 6) q398
                                             have q400 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q4 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                                               (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _)) q399
                                             have q401 := HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (L u) 1.000001) _ _ (HeckeWeil.Money.NormLemma.rr q16) q400
                                             have q402 := HeckeWeil.Money.Translate.yes _ _ q401 (@And.right _ _ (@P_bounds u))
                                             have q404 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 1 1 q4)
                                             have q405 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q3) _ q404
                                             have q406 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 0 q3 + (q5 + HeckeWeil.Money.scale 200 (Real.log 1)))
                                             have q407 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr q2)
                                             have q413 := fun (q1 : ¬seedGridV u ≤ ParamV.D u) => have q331 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.n_le _ _ _ _ q330 q329) q1 :);
                                               have q332 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.Translate.nn _ _ q329) (HeckeWeil.Money.refuteLe _ _ q331) :); have q340 := (HeckeWeil.Money.protectCut _ q328
                                               (HeckeWeil.Money.stepTL _ _ _ q332 q339) :); have q341 := (HeckeWeil.Money.protectCut _ q323 q340 (HeckeWeil.Money.DB.evenNN q4 2500) :); have q344 := (HeckeWeil.Money.DB.evenPos _ 100
                                               (HeckeWeil.Money.stepTL _ _ _ q341 q343) :); have q348 := (HeckeWeil.Money.DB.evenPos _ 200000000 (HeckeWeil.Money.stepTL _ _ _ q344 q347) :);
                                               have q377 := (HeckeWeil.Money.protectCut _ q372 q376 (HeckeWeil.Money.refuteLe _ _ q331) q339 :); have q378 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q19) _ _ _
                                               (HeckeWeil.Money.Bridge.right q24) q348 q377 :); have q385 := (HeckeWeil.Money.protectCut _ q384 q340 (HeckeWeil.Money.relax _ _ q341) :); have q386 := (HeckeWeil.Money.DB.mulLogP _ _
                                               (HeckeWeil.Money.stepTL _ _ _ q332 q339) :); have q403 := (HeckeWeil.Money.protectCut _ q264 (HeckeWeil.Money.protectCut _ q294) (HeckeWeil.Money.protectCut _ q317) q378
                                               (HeckeWeil.Money.DB.logPosLe _ _ q344 q347) q385 (HeckeWeil.Money.DB.logPosLe _ _ q341 q343) (HeckeWeil.Money.DB.mulLogP _ _ q340) q386 q387
                                               (HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl) HeckeWeil.Money.LogConst.upper q402 (HeckeWeil.Money.DB.powLog q2 100) (HeckeWeil.Money.DB.powLog (P u) 200000000)
                                               (HeckeWeil.Money.DB.powLog q4 5000) (HeckeWeil.Money.DB.mulScale 99 0 q3) :); have q408 := (HeckeWeil.Money.Translate.unitP _ q407 (HeckeWeil.Money.stepTL _ _ _ q341 q343) :);
                                               have q409 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.right q2) HeckeWeil.Money.DB.onePos q408 :);
                                               have q410 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 100 _ _ _ _ (@HeckeWeil.Money.payRight 100 _ _ q5 _ (HeckeWeil.Money.payLeaf 100 100 (Real.log 1))))
                                               (@HeckeWeil.Money.payLeft 100 _ q14 _ q3 (@HeckeWeil.Money.payLeaf 0 100 q3)) q409 :); have q411 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q405 q406 q403) q410 :);
                                               have q412 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q8 q12) q411 :); (HeckeWeil.Money.crash _ q412 :)
                                             exact Classical.byContradiction q413)) (layoutPatternV D.arena l _ β)
    (C := u.X) (by (set_option backward.isDefEq.respectTransparency false in
                    have q2 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                    have q3 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                    have q4 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                      (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
                    have q5 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q3 q4) (Param.r_eq u.base)
                    have q6 := HeckeWeil.Money.stepTL _ _ _ q2 (HeckeWeil.Money.flipEq _ _ q5)
                    have q8 := fun (q1 : ¬0 < X u) => have q7 := (HeckeWeil.Money.refuteLt _ (Nat.cast (Param.r u.base)) q1 :); (HeckeWeil.Money.badPair _ _ q6 q7 :)
                    exact Classical.byContradiction q8)) ?_ (fek_fitsV u W.pos) ?_
    (W.station none) (u.j_sized D.large W.pos none) x
  · intro w
    show |(β (l.mark w) : ℝ)| ≤ u.r
    exact_mod_cast hβ _
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := 2 * (s * L u ^ 5) * L u ^ 1000
     let q4 : ℝ := Nat.cast (rowsV u)
     let q5 : ℝ := Nat.cast (cellsV u)
     let q6 := q5⁻¹
     let q7 := Real.log q6
     let q8 := HeckeWeil.Money.scale 75776000000 (Real.log 1) + HeckeWeil.Money.scale 40960000 q7
     have q9 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log q5)
     let q10 := Real.log (Nat.cast (Param.r u.base))
     let q11 := HeckeWeil.Money.scale 37888000000 (Real.log q10)
     have q12 := HeckeWeil.Money.payRight _ _ _ q8 _ (HeckeWeil.Money.payLeft _ _ _ q11 _ q9)
     have q13 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2626396160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219153529480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q12
     let q14 := HeckeWeil.Money.NormLemma.qp 99 0 * q10
     let q15 := Real.log q14
     let q16 := HeckeWeil.Money.scale 81920000000 q15
     let q17 := q14 ^ 2000
     let q18 := Real.log q17
     let q19 := HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 40960000 q18
     let q20 := q16 + q19
     let q21 := Real.log (q4 * s)
     let q22 := HeckeWeil.Money.scale 40960000 q21 + HeckeWeil.Money.scale 40960000 (Real.log q4)
     let q23 := q17 * (q4 * s)
     let q24 := Real.log q23
     let q25 := HeckeWeil.Money.scale 40960000 q24
     let q26 := HeckeWeil.Money.scale 40960000 (Real.log s) + q25
     let q27 := q22 + q26
     let q28 := q20 + q27
     let q29 := Real.log (q6 * q23)
     let q30 := HeckeWeil.Money.scale 40960000 q29
     let q31 := q14 ^ 1000
     let q32 := Real.log q31
     let q33 := HeckeWeil.Money.scale 40960000 q32
     let q34 := q14 ^ 5
     let q35 := Real.log q34
     let q36 := HeckeWeil.Money.scale 40960000 q35
     let q37 := q33 + q36
     let q38 := q30 + q37
     let q39 := q34 * s
     let q40 := Real.log q39
     let q41 := q31 * q39
     let q42 := HeckeWeil.Money.scale 40960000 (Real.log q41)
     let q43 := HeckeWeil.Money.scale 40960000 q40 + q42
     let q44 := HeckeWeil.Money.NormLemma.qp 1 0 * q41
     let q45 := Real.log q44
     let q46 := HeckeWeil.Money.scale 40960000 q45
     let q47 := q43 + (q46 + HeckeWeil.Money.scale 37888000000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
     let q48 := q38 + q47
     let q49 : ℝ := Nat.cast u.base.t
     let q50 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q49
     let q51 := Real.log q50
     let q52 := HeckeWeil.Money.scale 37888000000 q51
     let q53 := Real.log q49
     let q54 := q52 + HeckeWeil.Money.scale 37888000000 q53
     let q55 := q14 ^ 70
     let q56 := Real.log q55
     let q57 := HeckeWeil.Money.scale 40960000 q56
     let q58 := q55 * q4
     let q59 := Real.log q58
     let q60 := HeckeWeil.Money.scale 40960000 q59
     let q61 := q57 + q60
     let q62 := q54 + q61
     let q63 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * q58)
     let q64 := HeckeWeil.Money.scale 40960000 q63
     let q65 := q64 + HeckeWeil.Money.scale 37888000000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 37888000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
     let q66 := q62 + q65
     let q67 := q48 + q66
     have q68 := HeckeWeil.Money.payLeft _ _ _ q67 _ (HeckeWeil.Money.payLeft _ _ _ q28 _ q13)
     let q69 := HeckeWeil.Money.scale 81920000 (Real.log q5) + q11
     have q70 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 75776000000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q7)
     have q71 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2626396160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219153529480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q69 _ q70)
     have q72 := HeckeWeil.Money.payLeft _ _ _ q67 _ (HeckeWeil.Money.payLeft _ _ _ q28 _ q71)
     have q73 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q68) q72 (HeckeWeil.Money.flipEq _ _ (Real.log_inv q5))
     let q74 := HeckeWeil.Money.scale 81920000 q7
     let q75 := HeckeWeil.Money.scale 75776000000 (Real.log 1) + q74 + q69
     let q76 := HeckeWeil.Money.scale 2626396160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219153529480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q75
     have q77 := HeckeWeil.Money.payRight _ _ _ q76 _ (@HeckeWeil.Money.payLeft 81920000000 _ q20 q27 q15 (@HeckeWeil.Money.payLeft 81920000000 _ q16 q19 q15 (@HeckeWeil.Money.payLeaf 0 81920000000 q15)))
     let q78 := HeckeWeil.Money.scale 0 q15
     have q79 := HeckeWeil.Money.payScale 40960000 2000 (q76 + (q78 + q19 + q27) + q67) (q76 + q28 + q67) q15 (HeckeWeil.Money.payLeft _ _ _ q67 _ q77)
     have q80 := HeckeWeil.Money.payLeft _ _ _ q27 _ (@HeckeWeil.Money.payRight 40960000 q19 _ q78 q18 (@HeckeWeil.Money.payRight 40960000 _ _ _ q18 (@HeckeWeil.Money.payLeaf 40960000 40960000 q18)))
     have q81 := HeckeWeil.Money.payLeft _ _ _ q67 _ (HeckeWeil.Money.payRight _ _ _ q76 _ q80)
     have q82 := HeckeWeil.Money.payLe _ _ _ _ _ _ q79 q81 (@HeckeWeil.Money.flipEq q18 _ (@HeckeWeil.Money.DB.powLog q14 2000))
     have q83 := HeckeWeil.Money.payLeft _ _ _ q47 _ (@HeckeWeil.Money.payRight 40960000 _ q37 q30 q32 (@HeckeWeil.Money.payLeft 40960000 _ q33 q36 q32 (@HeckeWeil.Money.payLeaf 0 40960000 q32)))
     let q84 := HeckeWeil.Money.scale 81920000 q18
     let q85 := HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q84
     let q86 := q76 + (q78 + q85 + q27)
     have q87 := HeckeWeil.Money.payRight _ _ _ q86 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q83)
     have q88 := HeckeWeil.Money.payRight _ _ _ q76 _ (@HeckeWeil.Money.payLeft 40960000000 _ _ q27 q15 (@HeckeWeil.Money.payLeft 40960000000 q78 _ q85 q15 (@HeckeWeil.Money.payLeaf 0 40960000000 q15)))
     let q89 := HeckeWeil.Money.scale 0 q32
     let q90 := q30 + (q89 + q36) + q47 + q66
     let q91 := q76 + (HeckeWeil.Money.scale 40960000000 q15 + q85 + q27)
     have q92 := HeckeWeil.Money.payScale 40960000 1000 (q86 + q90) (q91 + q90) q15 (HeckeWeil.Money.payLeft _ _ _ q90 _ q88)
     have q93 := HeckeWeil.Money.payLe _ _ _ _ _ _ q87 q92 (@HeckeWeil.Money.weakenEq q32 _ (@HeckeWeil.Money.DB.powLog q14 1000))
     have q94 := HeckeWeil.Money.stepLL _ _ _ q73 (HeckeWeil.Money.stepLL _ _ _ q82 q93)
     have q95 := HeckeWeil.Money.payLeft _ _ _ q47 _ (@HeckeWeil.Money.payRight 40960000 _ _ q30 q35 (@HeckeWeil.Money.payRight 40960000 _ q36 q89 q35 (@HeckeWeil.Money.payLeaf 0 40960000 q35)))
     have q96 := HeckeWeil.Money.payRight _ _ _ q91 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q95)
     have q97 := HeckeWeil.Money.payRight _ _ _ q76 _ (@HeckeWeil.Money.payLeft 204800000 _ _ q27 q15 (@HeckeWeil.Money.payLeft 204800000 _ _ q85 q15 (@HeckeWeil.Money.payLeaf 40960000000 204800000 q15)))
     let q98 := HeckeWeil.Money.scale 0 q35
     let q99 := q30 + (q89 + q98)
     let q100 := q99 + q47
     let q101 := q100 + q66
     let q102 := q76 + (HeckeWeil.Money.scale 41164800000 q15 + q85 + q27)
     have q103 := HeckeWeil.Money.payScale 40960000 5 (q91 + q101) (q102 + q101) q15 (HeckeWeil.Money.payLeft _ _ _ q101 _ q97)
     have q104 := HeckeWeil.Money.payLe _ _ _ _ _ _ q96 q103 (@HeckeWeil.Money.weakenEq q35 _ (@HeckeWeil.Money.DB.powLog q14 5))
     have q105 := HeckeWeil.Money.payLeft _ _ _ q65 _ (@HeckeWeil.Money.payRight 40960000 _ q61 q54 q56 (@HeckeWeil.Money.payLeft 40960000 _ q57 q60 q56 (@HeckeWeil.Money.payLeaf 0 40960000 q56)))
     have q106 := HeckeWeil.Money.payRight _ _ _ q102 _ (HeckeWeil.Money.payRight _ _ _ q100 _ q105)
     have q107 := HeckeWeil.Money.payRight _ _ _ q76 _ (@HeckeWeil.Money.payLeft 2867200000 _ _ q27 q15 (@HeckeWeil.Money.payLeft 2867200000 _ _ q85 q15 (@HeckeWeil.Money.payLeaf 41164800000 2867200000 q15)))
     let q108 := q54 + (HeckeWeil.Money.scale 0 q56 + q60)
     let q109 := q100 + (q108 + q65)
     let q110 := HeckeWeil.Money.scale 44032000000 q15
     let q111 := q110 + q85 + q27
     let q112 := q76 + q111 + q109
     have q113 := HeckeWeil.Money.payScale 40960000 70 (q102 + q109) q112 q15 (HeckeWeil.Money.payLeft _ _ _ q109 _ q107)
     have q114 := HeckeWeil.Money.payLe _ _ _ _ _ _ q106 q113 (@HeckeWeil.Money.weakenEq q56 _ (@HeckeWeil.Money.DB.powLog q14 70))
     have q115 := HeckeWeil.Money.payLeaf 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 378880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q116 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219153529480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q115
     have q117 := HeckeWeil.Money.payLeft _ _ _ q111 _ (HeckeWeil.Money.payLeft _ _ _ q75 _ q116)
     let q118 := HeckeWeil.Money.scale 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219153529480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q75 + q111
     let q119 := q118 + q109
     have q120 := HeckeWeil.Money.payScale 37888000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q119 q112 1 (HeckeWeil.Money.payLeft _ _ _ q109 _ q117)
     have q121 := HeckeWeil.Money.payLeaf 37888000000 37888000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q122 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219153529480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q121
     have q123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1) _ q122
     have q124 := HeckeWeil.Money.payLeft _ _ _ q111 _ (HeckeWeil.Money.payLeft _ _ _ q75 _ q123)
     have q125 := HeckeWeil.Money.payScale 37888000000 1 q119 (HeckeWeil.Money.scale 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 75776000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219153529480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q75 + q111 + q109) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (HeckeWeil.Money.payLeft _ _ _ q109 _ q124)
     have q126 := HeckeWeil.Money.payLe _ _ _ _ _ _ q120 q125 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have q127 := HeckeWeil.Money.payLeaf 37888000000 37888000000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q128 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
       (HeckeWeil.Money.payRight _ _ _ q64 _ q127)
     have q129 := HeckeWeil.Money.payRight _ _ _ q100 _ (HeckeWeil.Money.payRight _ _ _ q108 _ q128)
     have q130 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q109 _ q124) (HeckeWeil.Money.payRight _ _ _ q118 _ q129) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
     have q131 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q104 q114) (HeckeWeil.Money.stepLL _ _ _ q126 q130)
     have q132 := HeckeWeil.Money.payLeaf 75776000000 75776000000 (Real.log 1)
     have q133 := HeckeWeil.Money.payLeft _ _ _ q69 _ (HeckeWeil.Money.payLeft _ _ _ q74 _ q132)
     have q134 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219153529480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q133
     let q135 := q64 + HeckeWeil.Money.scale 75776000000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q136 := HeckeWeil.Money.payLeft _ _ _ (q100 + (q108 + (q135 + (HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 37888000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ q111 _ q134)
     have q137 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 75776000000 _) q136 (HeckeWeil.Money.flipEq _ _ Real.log_one)
     have q138 := HeckeWeil.Money.payLeaf 0 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q139 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q138
     have q140 := HeckeWeil.Money.payRight _ _ _ q108 _ (HeckeWeil.Money.payRight _ _ _ q135 _ q139)
     let q141 := HeckeWeil.Money.scale 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219153529480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 151552000000 (Real.log 1) + q74 + q69)
     let q142 := q141 + q111
     have q143 := HeckeWeil.Money.payRight _ _ _ q142 _ (HeckeWeil.Money.payRight _ _ _ q100 _ q140)
     let q144 := q100 + (q108 + (q135 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q145 := HeckeWeil.Money.payScale 37888000000 1 (q142 + q144) (q142 + (q100 + (q108 + (q135 + (HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q143
     have q146 := HeckeWeil.Money.payLeaf 0 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have q147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q146
     have q148 := HeckeWeil.Money.payRight _ _ _ q108 _ (HeckeWeil.Money.payRight _ _ _ q135 _ q147)
     have q149 := HeckeWeil.Money.payRight _ _ _ q142 _ (HeckeWeil.Money.payRight _ _ _ q100 _ q148)
     have q150 := HeckeWeil.Money.payLeft _ _ _ q27 _ (@HeckeWeil.Money.payRight 37888000000 q85 _ q110 _ (@HeckeWeil.Money.payLeft 37888000000 _ _ q84 _ (@HeckeWeil.Money.payLeaf 37888000000 37888000000 _)))
     have q151 := HeckeWeil.Money.payLeft _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q141 _ q150)
     have q152 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q145 q149) q151 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
     let q153 := HeckeWeil.Money.scale 113664000000 (Real.log 1) + q74
     let q154 := q153 + q69
     have q155 := HeckeWeil.Money.payLeaf 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077753480000 75776000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37888000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q155
     have q157 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1) _ q156
     let q158 := q110 + (HeckeWeil.Money.scale 75776000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q84)
     let q159 := q158 + q27
     have q160 := HeckeWeil.Money.payLeft _ _ _ q159 _ (HeckeWeil.Money.payLeft _ _ _ q154 _ q157)
     let q161 := HeckeWeil.Money.scale 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077753480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q154 + q159
     have q162 := HeckeWeil.Money.payScale 37888000000 2 (q161 + q144)
       (HeckeWeil.Money.scale 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219153529480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q154 + q159 + q144) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q144 _ q160)
     have q163 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219153529480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 37888000000 q153 _ q69 _ (@HeckeWeil.Money.payLeft 37888000000 _ _ q74 _ (@HeckeWeil.Money.payLeaf 113664000000 37888000000 _)))
     have q164 := HeckeWeil.Money.payLeft _ _ _ q144 _ (HeckeWeil.Money.payLeft _ _ _ q159 _ q163)
     have q165 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q146
     have q166 := HeckeWeil.Money.payRight _ _ _ q108 _ (HeckeWeil.Money.payRight _ _ _ q135 _ q165)
     have q167 := HeckeWeil.Money.payRight _ _ _ q161 _ (HeckeWeil.Money.payRight _ _ _ q100 _ q166)
     have q168 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q162 q164) q167 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
     have q169 := HeckeWeil.Money.stepLL _ _ _ q137 (HeckeWeil.Money.stepLL _ _ _ q152 q168)
     have q170 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37888000000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 40960000 q45)
     have q171 := HeckeWeil.Money.payRight _ _ _ q99 _ (HeckeWeil.Money.payRight _ _ _ q43 _ q170)
     let q172 := q135 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
     let q173 := q108 + q172
     have q174 := HeckeWeil.Money.payRight _ _ _ q161 _ (HeckeWeil.Money.payLeft _ _ _ q173 _ q171)
     have q175 := HeckeWeil.Money.payLeaf 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077753480000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q176 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37888000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q175
     have q177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1) _ q176
     have q178 := HeckeWeil.Money.payLeft _ _ _ q159 _ (HeckeWeil.Money.payLeft _ _ _ q154 _ q177)
     let q179 := HeckeWeil.Money.scale 0 q45
     let q180 := q179 + HeckeWeil.Money.scale 37888000000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let q181 := q43 + q180
     have q182 := HeckeWeil.Money.payLeft _ _ _ (q99 + q181 + q173) _ q178
     have q183 := HeckeWeil.Money.payRight _ _ _ q99 _ (@HeckeWeil.Money.payLeft 40960000 q43 _ q180 _ (@HeckeWeil.Money.payRight 40960000 q42 _ _ _ (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
     let q184 := HeckeWeil.Money.scale 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077794440000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q154
     let q185 := q184 + q159
     have q186 := HeckeWeil.Money.payRight _ _ _ q185 _ (HeckeWeil.Money.payLeft _ _ _ q173 _ q183)
     have q187 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q5)
     have q188 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q5) q187
     have q189 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q4)
     have q190 := HeckeWeil.Money.relax _ _ (@WorkshopV.pos u D s W)
     have q191 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q14 1000) (HeckeWeil.Money.DB.mulNN _ _ q189 q190)
     have q192 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q14 (@HeckeWeil.Money.NormLemma.co₂ _ q10 q10 _ _ (@HeckeWeil.Money.NormLemma.rr q10) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm q10 _)) (HeckeWeil.Money.NormLemma.qp_nat 4)
     have q193 := HeckeWeil.Money.NormLemma.tr _ _ _ q192 (HeckeWeil.Money.NormLemma.rpnat q14 4)
     let q194 := q10 * 100
     have q195 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q194 (Nat.cast (OfNat.ofNat (nat_lit 5)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 5) q193
     have q196 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q195
     have q197 := HeckeWeil.Money.NormLemma.tr _ _ _ q196 (HeckeWeil.Money.NormLemma.ticomm s q34)
     have q198 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q197
     have q199 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q194 _ q14 (@HeckeWeil.Money.NormLemma.co₂ _ q10 q10 _ _ (@HeckeWeil.Money.NormLemma.rr q10) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm q10 _)) (HeckeWeil.Money.NormLemma.qp_nat 999)
     have q200 := HeckeWeil.Money.NormLemma.tr _ _ _ q199 (HeckeWeil.Money.NormLemma.rpnat q14 999)
     have q201 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q194 (Nat.cast (OfNat.ofNat (nat_lit 1000)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 1000) q200
     have q202 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q198 q201
     have q203 := HeckeWeil.Money.NormLemma.tr _ _ _ q202 (@HeckeWeil.Money.NormLemma.tr _ _ q44 (@HeckeWeil.Money.NormLemma.tiass _ q39 q31) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q41 (@HeckeWeil.Money.NormLemma.rr _)
       (@HeckeWeil.Money.NormLemma.ticomm q39 q31)))
     have q204 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q194 _ q14 (@HeckeWeil.Money.NormLemma.co₂ _ q10 q10 _ _ (@HeckeWeil.Money.NormLemma.rr q10) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm q10 _)) (HeckeWeil.Money.NormLemma.qp_nat 1999)
     have q205 := HeckeWeil.Money.NormLemma.tr _ _ _ q204 (HeckeWeil.Money.NormLemma.rpnat q14 1999)
     have q206 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q194 (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 2000) q205
     have q207 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q206
     have q208 := HeckeWeil.Money.NormLemma.tr _ _ _ q207 (HeckeWeil.Money.NormLemma.ticomm s q17)
     have q209 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q208 (HeckeWeil.Money.NormLemma.rr q6)
     have q210 := HeckeWeil.Money.NormLemma.tr _ _ _ q209 (@HeckeWeil.Money.NormLemma.ticomm _ q6)
     have q211 := HeckeWeil.Money.NormLemma.tr _ (s * L u ^ 2000 * q6 :) _ (HeckeWeil.Money.Translate.rdiv (widthV u s) q5) q210
     have q212 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q211
     have q213 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) (@HeckeWeil.Money.NormLemma.tr _ _ q23 (@HeckeWeil.Money.NormLemma.tiass q17 s q4) (@HeckeWeil.Money.NormLemma.co₂ _ q17 q17 _ _
       (@HeckeWeil.Money.NormLemma.rr q17) (@HeckeWeil.Money.NormLemma.ticomm s q4)))
     have q214 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass q6 _ q4) q213
     have q215 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q4 _) q214
     have q216 := HeckeWeil.Money.Translate.r_le _ _ _ _ q203 (HeckeWeil.Money.NormLemma.tr _ _ _ q212 q215)
     have q221 := HeckeWeil.Money.payLeft _ _ _ q181 _ (@HeckeWeil.Money.payRight 40960000 _ _ q30 q32 (@HeckeWeil.Money.payLeft 40960000 q89 q33 q98 q32 (@HeckeWeil.Money.payLeaf 0 40960000 q32)))
     have q222 := HeckeWeil.Money.payRight _ _ _ q185 _ (HeckeWeil.Money.payLeft _ _ _ q173 _ q221)
     let q223 := q30 + (q33 + q98)
     have q224 := HeckeWeil.Money.payRight _ _ _ q223 _ (@HeckeWeil.Money.payLeft 40960000 q43 _ q180 q40 (@HeckeWeil.Money.payLeft 40960000 _ _ q42 q40 (@HeckeWeil.Money.payLeaf 40960000 40960000 q40)))
     have q225 := HeckeWeil.Money.payRight _ _ _ q185 _ (HeckeWeil.Money.payLeft _ _ _ q173 _ q224)
     have q230 := fun (q226 : 0 < q44) => have q229 := (fun (q227 : q41 ≤ 0) => have q228 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q41) q227 :); (HeckeWeil.Money.absurdLe _ _ q228 q226 :) :);
       (HeckeWeil.Money.refuteLe _ _ q229 :)
     have q233 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 q21) _ (HeckeWeil.Money.payLeaf 0 40960000 (Real.log q4))
     have q234 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log s) + q25) _ q233
     have q235 := HeckeWeil.Money.payRight _ _ _ q184 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q234)
     let q236 := q223 + (HeckeWeil.Money.scale 81920000 q40 + q42 + q180) + q173
     have q237 := HeckeWeil.Money.payRight _ _ _ q158 _ (@HeckeWeil.Money.payRight 40960000 _ q26 q22 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q25 _ (@HeckeWeil.Money.payLeaf 0 40960000 _)))
     have q238 := HeckeWeil.Money.payLeft _ _ _ q236 _ (HeckeWeil.Money.payRight _ _ _ q184 _ q237)
     have q239 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q236 _ q235) q238
     have q240 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log q4)) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q21)
     have q241 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log s) + q25) _ q240
     have q242 := HeckeWeil.Money.payRight _ _ _ q184 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q241)
     have q243 := HeckeWeil.Money.DB.rpPos _ q49 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q244 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
     have q245 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q49 q49
       (HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q49)))
     have q246 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q244 q245) (Param.r_eq u.base)
     have q247 := HeckeWeil.Money.stepTL _ _ _ q243 (HeckeWeil.Money.flipEq _ _ q246)
     have q248 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
       (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q244 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
     have q249 := HeckeWeil.Money.Translate.r_le _ _ _ _ q248 (HeckeWeil.Money.NormLemma.rr (P u))
     have q250 := HeckeWeil.Money.Translate.yes _ _ q249 (@And.left _ _ (@P_bounds u))
     have q251 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q247) q250
     have q252 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 44) (HeckeWeil.Money.NormLemma.qp_nat 1999)
     have q253 := HeckeWeil.Money.NormLemma.qp_mul 44 0 1999 0 89999 0 rfl
     have q254 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 45 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 45 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q252 q253)
     have q255 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q254
     have q256 := HeckeWeil.Money.NormLemma.tr _ _ _ q255 (HeckeWeil.Money.NormLemma.rpnat (P u) 89999)
     have q257 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (45 * A)) q256
     have q258 := HeckeWeil.Money.Translate.r_le _ _ _ _ q257 (HeckeWeil.Money.NormLemma.rr q4)
     have q259 := HeckeWeil.Money.Translate.yes _ _ q258 (@And.left _ _ (@rows_boundsV u))
     have q260 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 90000 q251) q259
     have q261 := HeckeWeil.Money.DB.mulPP _ _ q260 (@WorkshopV.pos u D s W)
     have q262 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q261)
     have q263 := HeckeWeil.Money.payLe _ _ _ _ _ _ q239 (HeckeWeil.Money.payLeft _ _ _ q236 _ q242) q262
     have q264 := HeckeWeil.Money.payLeft _ _ _ q181 _ (@HeckeWeil.Money.payRight 40960000 _ q37 q30 q35 (@HeckeWeil.Money.payRight 40960000 q98 q36 q33 q35 (@HeckeWeil.Money.payLeaf 0 40960000 q35)))
     let q265 := HeckeWeil.Money.scale 81920000 q21 + HeckeWeil.Money.scale 0 (Real.log q4)
     have q266 := HeckeWeil.Money.payRight _ _ _ (q184 + (q158 + (q265 + (HeckeWeil.Money.scale 0 (Real.log s) + q25)))) _ (HeckeWeil.Money.payLeft _ _ _ q173 _ q264)
     have q267 := HeckeWeil.Money.payRight _ _ _ q158 _ (@HeckeWeil.Money.payRight 40960000 _ q26 q265 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q25 _ (@HeckeWeil.Money.payLeaf 0 40960000 _)))
     let q268 := q38 + q181
     let q269 := q268 + q173
     have q270 := HeckeWeil.Money.payLeft _ _ _ q269 _ (HeckeWeil.Money.payRight _ _ _ q184 _ q267)
     have q276 := fun (q271 : 0 < q41) (q272 : 0 ≤ q31) => have q275 := (fun (q273 : q39 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q272 q273) q271 :); (HeckeWeil.Money.refuteLe _ _ q275 :)
     let q282 := q265 + q26
     have q283 := HeckeWeil.Money.payLeft _ _ _ q282 _ (@HeckeWeil.Money.payRight 37888000000 q85 _ q110 _ (@HeckeWeil.Money.payLeft 37888000000 _ _ q84 _ (@HeckeWeil.Money.payLeaf 37888000000 37888000000 _)))
     let q284 := HeckeWeil.Money.scale 81920000 (Real.log q5) + HeckeWeil.Money.scale 0 (Real.log q10)
     let q285 := q153 + q284
     let q286 := HeckeWeil.Money.scale 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077794440000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q285
     have q287 := HeckeWeil.Money.payLeft _ _ _ q269 _ (HeckeWeil.Money.payRight _ _ _ q286 _ q283)
     have q288 := HeckeWeil.Money.payLeaf 0 37888000000 (Real.log q10)
     have q289 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log q5)) _ q288
     have q290 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077794440000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q153 _ q289)
     have q291 := HeckeWeil.Money.payLeft _ _ _ (q158 + q282) _ q290
     have q292 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q287 (HeckeWeil.Money.payLeft _ _ _ q269 _ q291)
     have q293 := HeckeWeil.Money.payRight _ _ _ q286 _ (@HeckeWeil.Money.payLeft 37888000000 _ _ q282 q15 (@HeckeWeil.Money.payLeft 37888000000 q110 q16 q85 q15 (@HeckeWeil.Money.payLeaf 44032000000 37888000000 q15)))
     have q298 := fun (q294 : 0 < q34) => have q297 := (fun (q295 : q14 ≤ 0) => have q296 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.oddSame q14 2) q295 :); (HeckeWeil.Money.absurdLe _ _ q296 q294 :) :);
       (HeckeWeil.Money.refuteLe _ _ q297 :)
     have q304 := fun (q299 : 0 < q39) (q300 : 0 ≤ s) => have q303 := (fun (q301 : q34 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q301 q300) q299 :); (HeckeWeil.Money.refuteLe _ _ q303 :)
     have q308 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q18)
     let q309 := HeckeWeil.Money.scale 40960000 q21 + HeckeWeil.Money.scale 0 (Real.log q4)
     have q310 := HeckeWeil.Money.payLeft _ _ _ (q309 + q26) _ (HeckeWeil.Money.payRight _ _ _ q16 _ q308)
     have q311 := HeckeWeil.Money.payLeft _ _ _ q269 _ (HeckeWeil.Money.payRight _ _ _ q286 _ q310)
     have q312 := HeckeWeil.Money.payRight _ _ _ (q16 + q85) _ (HeckeWeil.Money.payLeft _ _ _ q26 _ q240)
     have q313 := HeckeWeil.Money.payLeft _ _ _ q269 _ (HeckeWeil.Money.payRight _ _ _ q286 _ q312)
     have q314 := HeckeWeil.Money.payRight _ _ _ q20 _ (@HeckeWeil.Money.payRight 40960000 q26 _ q309 q24 (@HeckeWeil.Money.payRight 40960000 q25 _ _ q24 (@HeckeWeil.Money.payLeaf 40960000 40960000 q24)))
     have q315 := HeckeWeil.Money.payLeft _ _ _ q269 _ (HeckeWeil.Money.payRight _ _ _ q286 _ q314)
     have q319 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q56) _ (HeckeWeil.Money.payLeaf 0 40960000 q59)
     have q320 := HeckeWeil.Money.payLeft _ _ _ q172 _ (HeckeWeil.Money.payRight _ _ _ q54 _ q319)
     let q321 := HeckeWeil.Money.scale 40960000 (Real.log s) + HeckeWeil.Money.scale 81920000 q24
     let q322 := q286 + (q20 + (q309 + q321))
     have q323 := HeckeWeil.Money.payRight _ _ _ q322 _ (HeckeWeil.Money.payRight _ _ _ q268 _ q320)
     have q324 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q59) _ (HeckeWeil.Money.payLeaf 0 40960000 q56)
     have q325 := HeckeWeil.Money.payLeft _ _ _ q172 _ (HeckeWeil.Money.payRight _ _ _ q54 _ q324)
     have q326 := HeckeWeil.Money.payRight _ _ _ q322 _ (HeckeWeil.Money.payRight _ _ _ q268 _ q325)
     let q327 := q54 + (q57 + HeckeWeil.Money.scale 0 q59)
     have q328 := HeckeWeil.Money.payLeft _ _ _ (q268 + (q327 + q172)) _ (@HeckeWeil.Money.payRight 40960000 _ _ q286 _ (@HeckeWeil.Money.payRight 40960000 _ _ q20 _ (@HeckeWeil.Money.payLeft 40960000 q309 q22 q321 _ q233)))
     have q333 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 75776000000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 40960000 q63)
     have q334 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q333
     have q335 := HeckeWeil.Money.payRight _ _ _ q268 _ (HeckeWeil.Money.payRight _ _ _ q327 _ q334)
     let q336 := q20 + (q22 + q321)
     have q337 := HeckeWeil.Money.payRight _ _ _ (q286 + q336) _ q335
     have q338 := HeckeWeil.Money.payLeaf 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077794440000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q339 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37888000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q338
     have q340 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1) _ q339
     have q341 := HeckeWeil.Money.payLeft _ _ _ q336 _ (HeckeWeil.Money.payLeft _ _ _ q285 _ q340)
     let q342 := HeckeWeil.Money.scale 0 q63
     let q343 := q342 + HeckeWeil.Money.scale 75776000000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q344 := q343 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
     have q345 := HeckeWeil.Money.payLeft _ _ _ (q268 + (q327 + q344)) _ q341
     have q346 := HeckeWeil.Money.payLeft _ _ _ q344 _ (@HeckeWeil.Money.payRight 40960000 _ q61 q54 q59 (@HeckeWeil.Money.payRight 40960000 _ q60 q57 q59 (HeckeWeil.Money.payLeaf 0 40960000 q59)))
     let q347 := HeckeWeil.Money.scale 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077835400000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q285
     have q348 := HeckeWeil.Money.payRight _ _ _ (q347 + q336) _ (HeckeWeil.Money.payRight _ _ _ q268 _ q346)
     have q351 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077835400000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 40960000 _ q153 q284 q7 (@HeckeWeil.Money.payRight 40960000 _ q74 _ q7 (HeckeWeil.Money.payLeaf 40960000 40960000 q7)))
     let q352 := q62 + q344
     let q353 := q268 + q352
     have q354 := HeckeWeil.Money.payLeft _ _ _ q353 _ (HeckeWeil.Money.payLeft _ _ _ q28 _ q351)
     have q355 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log s)) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q24)
     have q356 := HeckeWeil.Money.payRight _ _ _ q20 _ (HeckeWeil.Money.payRight _ _ _ q22 _ q355)
     have q357 := HeckeWeil.Money.payLeft _ _ _ q353 _ (HeckeWeil.Money.payRight _ _ _ q347 _ q356)
     have q358 := HeckeWeil.Money.payLeft _ _ _ q352 _ (@HeckeWeil.Money.payLeft 40960000 q38 _ q181 q29 (@HeckeWeil.Money.payLeft 40960000 q30 _ q37 q29 (@HeckeWeil.Money.payLeaf 40960000 40960000 q29)))
     let q359 := HeckeWeil.Money.scale 113664000000 (Real.log 1) + HeckeWeil.Money.scale 40960000 q7 + q284
     let q360 := HeckeWeil.Money.scale 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077835400000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q359 + q28
     have q361 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr q194 _ q14 (@HeckeWeil.Money.NormLemma.co₂ _ q10 q10 _ _ (@HeckeWeil.Money.NormLemma.rr q10) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm q10 _)) (HeckeWeil.Money.NormLemma.qp_nat 69)
     have q362 := HeckeWeil.Money.NormLemma.tr _ _ _ q361 (HeckeWeil.Money.NormLemma.rpnat q14 69)
     have q363 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q194 (Nat.cast (OfNat.ofNat (nat_lit 70)))) _ (HeckeWeil.Money.Translate.rpowN (L u) 70) q362
     have q364 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q363
     have q365 := HeckeWeil.Money.NormLemma.tr _ _ _ q364 (HeckeWeil.Money.NormLemma.ticomm q4 q55)
     have q366 := HeckeWeil.Money.Translate.r_le _ _ _ _ q365 (HeckeWeil.Money.NormLemma.rr q5)
     have q367 := HeckeWeil.Money.Translate.yes _ _ q366 (@And.left _ _ (@cells_boundsV u))
     let q371 := HeckeWeil.Money.scale 81920000 q29 + q37
     have q372 := HeckeWeil.Money.payRight _ _ _ q371 _ (@HeckeWeil.Money.payRight 37888000000 _ q180 q43 _ (@HeckeWeil.Money.payRight 37888000000 _ _ q179 _ (@HeckeWeil.Money.payLeaf 0 37888000000 _)))
     have q373 := HeckeWeil.Money.payLeft _ _ _ (q52 + HeckeWeil.Money.scale 0 q53 + q61 + q344) _ q372
     have q374 := HeckeWeil.Money.payLeft _ _ _ q344 _ (@HeckeWeil.Money.payLeft 37888000000 _ q54 q61 q53 (@HeckeWeil.Money.payRight 37888000000 _ _ q52 q53 (@HeckeWeil.Money.payLeaf 0 37888000000 q53)))
     have q375 := HeckeWeil.Money.payRight _ _ _ (q371 + q181) _ q374
     have q376 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q360 _ q373) (HeckeWeil.Money.payRight _ _ _ q360 _ q375)
     have q377 := HeckeWeil.Money.payLeaf 37888000000 37888000000 q51
     have q378 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q53) _ q377
     have q379 := HeckeWeil.Money.payLeft _ _ _ q344 _ (HeckeWeil.Money.payLeft _ _ _ q61 _ q378)
     let q380 := q371 + (q43 + (q179 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
     have q381 := HeckeWeil.Money.payRight _ _ _ q360 _ (HeckeWeil.Money.payRight _ _ _ q380 _ q379)
     let q383 := HeckeWeil.Money.scale 1 q14
     let q384 := HeckeWeil.Money.scale 100 q10
     let q386 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q49)
     let q390 := HeckeWeil.Money.scale 0 q14
     let q391 := HeckeWeil.Money.scale 100 q50 + HeckeWeil.Money.scale 100 q386
     let q392 := q384 + q390 + q391
     have q393 := HeckeWeil.Money.payScale 1 1 q392 (q384 + q383 + q391) q14 (@HeckeWeil.Money.payLeft 1 _ _ _ q14 (@HeckeWeil.Money.payRight 1 _ q383 q384 q14 (@HeckeWeil.Money.payLeaf 0 1 q14)))
     have q394 := HeckeWeil.Money.payScale 1 100 q392 (HeckeWeil.Money.scale 200 q10 + q390 + q391) q10 (@HeckeWeil.Money.payLeft 100 _ _ q391 q10 (@HeckeWeil.Money.payLeft 100 q384 _ q390 q10 (@HeckeWeil.Money.payLeaf 100 100 q10)))
     have q396 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q50) _ (HeckeWeil.Money.payLeaf 0 100 q386)
     have q397 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q10 + q390) _ q396
     have q398 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q386) _ (HeckeWeil.Money.payLeaf 100 100 q50)
     have q399 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q10 + q390) _ q398
     have q401 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q10 + q390 + (HeckeWeil.Money.scale 200 q50 + HeckeWeil.Money.scale 0 q386))
     have q402 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q10) _ (HeckeWeil.Money.payLeaf 0 1 q14)
     have q403 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q50 + HeckeWeil.Money.scale 0 q386) _ q402
     have q409 := fun (q382 : q383 = q384) (q385 : q386 = q50) (q387 : 0 < q14) (q388 : q10 ≤ q386) => have q395 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q393 q394 (HeckeWeil.Money.weakenEq _ _ q382) :);
       have q400 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q397 q399 (HeckeWeil.Money.weakenEq _ _ q385) :); have q404 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q10 (@HeckeWeil.Money.payLeft 100 q384 _ q383 q10
       (@HeckeWeil.Money.payLeaf 100 100 q10))) (@HeckeWeil.Money.payRight 100 _ q391 _ q386 q396) q388 :); have q408 := (fun (q389 : q50 ≤ 0) => have q405 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q50 _
       (@HeckeWeil.Money.payRight 100 _ _ _ q50 q398) (@HeckeWeil.Money.payZero 100 _) q389) q404 :); have q406 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q401 q403 q387) q405 :);
       have q407 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q395 q400) q406 :); (HeckeWeil.Money.crash _ q407 :) :); (HeckeWeil.Money.refuteLe _ _ q408 :)
     have q410 := HeckeWeil.Money.NormLemma.ticomm q49 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q411 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q412 := HeckeWeil.Money.DB.logPosLe _ _ q247 (HeckeWeil.Money.weakenEq _ _ q246)
     have q415 := HeckeWeil.Money.payLeaf 0 2626017280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1
     have q416 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077835400000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q415
     have q417 := HeckeWeil.Money.payLeft _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q359 _ q416)
     let q418 := HeckeWeil.Money.scale 75776000000 q51
     let q419 := q418 + HeckeWeil.Money.scale 0 q53 + q61
     let q420 := q380 + (q419 + q344)
     let q421 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077835400000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q359 + q28 + q420
     have q422 := HeckeWeil.Money.payScale 378880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000121907767156 6931 q421 (q360 + q420) 1 (HeckeWeil.Money.payLeft _ _ _ q420 _ q417)
     have q423 := HeckeWeil.Money.payLeaf 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077835400000 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077671560000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q424 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37888000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q423
     have q425 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q424
     have q426 := HeckeWeil.Money.payLeft _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q359 _ q425)
     let q427 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 7577600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002438155506960000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q359 + q28 + q420
     have q428 := HeckeWeil.Money.payScale 378880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000121907767156 10000 q421 q427 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ q420 _ q426)
     have q429 := HeckeWeil.Money.payLt _ _ _ _ _ _ q422 q428 HeckeWeil.Money.LogConst.lower
     have q432 := HeckeWeil.Money.payLeaf 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219253697730000 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001218901809230000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q433 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37888000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q432
     have q434 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q433
     have q435 := HeckeWeil.Money.payLeft _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q359 _ q434)
     let q436 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219253697730000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q359 + q28 + q420
     have q437 := HeckeWeil.Money.payScale 378880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000121890180923 10000 q436 q427 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ q420 _ q435)
     have q438 := HeckeWeil.Money.payLeaf 0 2626396160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1
     have q439 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219253697730000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q438
     have q440 := HeckeWeil.Money.payLeft _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q359 _ q439)
     let q441 := HeckeWeil.Money.scale 2626396160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219253697730000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q359 + q28 + q420
     have q442 := HeckeWeil.Money.payScale 378880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000121890180923 6932 q436 q441 1 (HeckeWeil.Money.payLeft _ _ _ q420 _ q440)
     have q443 := HeckeWeil.Money.payLt _ _ _ _ _ _ q437 q442 HeckeWeil.Money.LogConst.upper
     have q444 := HeckeWeil.Money.payLeaf 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077753480000 175944250000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q445 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37888000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q444
     have q446 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2626396160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1) _ q445
     have q447 := HeckeWeil.Money.payLeft _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q359 _ q446)
     let q448 := HeckeWeil.Money.scale 2626396160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077753480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q359 + q28
     let q449 := q448 + q420
     have q450 := HeckeWeil.Money.payScale 9250000 19021 q449 q441 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q420 _ q447)
     have q451 := HeckeWeil.Money.payRight _ _ _ q380 _ (@HeckeWeil.Money.payRight 37888000000 q344 _ q419 _ (@HeckeWeil.Money.payRight 37888000000 _ _ q343 _ (@HeckeWeil.Money.payLeft 37888000000 _ _ _ _ q138)))
     have q452 := HeckeWeil.Money.payScale 9250000 4096 q449 (q448 + (q380 + (q419 + (q343 + (HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 37888000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q448 _ q451)
     have q453 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
     have q454 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
       (@HeckeWeil.Money.payRight 37888000000 _ _ q342 _ q127)
     have q455 := HeckeWeil.Money.payRight _ _ _ q380 _ (HeckeWeil.Money.payRight _ _ _ q419 _ q454)
     let q456 := q342 + HeckeWeil.Money.scale 37888000000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 37888000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
     have q457 := HeckeWeil.Money.payLeft _ _ _ q456 _ (@HeckeWeil.Money.payLeft 37888000000 _ _ q61 q53 (@HeckeWeil.Money.payRight 37888000000 _ _ q418 q53 (@HeckeWeil.Money.payLeaf 0 37888000000 q53)))
     have q458 := HeckeWeil.Money.payRight _ _ _ q448 _ (HeckeWeil.Money.payRight _ _ _ q380 _ q457)
     have q459 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q460 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q461 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q460
     have q462 := HeckeWeil.Money.NormLemma.tr _ _ _ q461 (@HeckeWeil.Money.NormLemma.ti1' _)
     have q463 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q462
     have q464 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q463) (HeckeWeil.Money.NormLemma.rr q49)
     have q465 := HeckeWeil.Money.Translate.yes _ _ q464 (Param.t_big u.base)
     have q466 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q465
     have q467 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q448 _ q455) q458 q466
     have q468 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q450 q452 q453) q467
     let q469 := q418 + HeckeWeil.Money.scale 37888000000 q53 + q61 + q456
     have q470 := HeckeWeil.Money.payLeft _ _ _ (q43 + (q179 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) _ (@HeckeWeil.Money.payLeft 40960000 q30 _ q37 q29
       (@HeckeWeil.Money.payLeaf 40960000 40960000 q29))
     have q471 := HeckeWeil.Money.payRight _ _ _ q448 _ (HeckeWeil.Money.payLeft _ _ _ q469 _ q470)
     have q472 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 40960000 q45)
     have q473 := HeckeWeil.Money.payRight _ _ _ q38 _ (HeckeWeil.Money.payRight _ _ _ q43 _ q472)
     have q474 := HeckeWeil.Money.payRight _ _ _ q448 _ (HeckeWeil.Money.payLeft _ _ _ q469 _ q473)
     let q476 := q38 + (q43 + (q46 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
     have q477 := HeckeWeil.Money.payRight _ _ _ q476 _ (@HeckeWeil.Money.payLeft 37888000000 q62 _ q456 q51 (@HeckeWeil.Money.payLeft 37888000000 q54 _ q61 q51 (@HeckeWeil.Money.payLeft 37888000000 q52 q418 _ q51 q377)))
     let q478 := q62 + q456
     let q479 := q476 + q478
     have q480 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 113664000000 (Real.log 1) + HeckeWeil.Money.scale 40960000 q7) _ q289
     have q481 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2626396160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077753480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q480
     have q482 := HeckeWeil.Money.payLeft _ _ _ q479 _ (HeckeWeil.Money.payLeft _ _ _ q28 _ q481)
     have q486 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q386) _ (HeckeWeil.Money.payLeaf 0 1 q50)
     have q487 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q10) _ q486
     have q488 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q50) _ (HeckeWeil.Money.payLeaf 1 1 q386)
     have q489 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q10) _ q488
     have q494 := fun (q483 : q386 = q50) (q484 : q386 ≤ q10) => have q490 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q487 q489 (HeckeWeil.Money.flipEq _ _ q483) :); have q493 := (fun (q485 : q10 < q50) =>
       have q491 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q386 q10 q489 (@HeckeWeil.Money.payLeft 1 _ _ _ q10 (@HeckeWeil.Money.payLeaf 1 1 q10)) q484) (@HeckeWeil.Money.payLt 0 _ _ _ q10 q50
       (@HeckeWeil.Money.payLeft 1 _ _ _ q10 (@HeckeWeil.Money.payLeaf 1 1 q10)) q487 q485) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q490 q491) :) :); (HeckeWeil.Money.refuteLt _ _ q493 :)
     have q495 := HeckeWeil.Money.DB.logPosLe _ _ q243 (HeckeWeil.Money.flipEq _ _ q246)
     have q496 := HeckeWeil.Money.protectCut _ q494 (HeckeWeil.Money.DB.rpLog _ _ _ q410 q411) q495
     have q499 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2626396160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077753480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 37888000000 q8 _ q69 _ (@HeckeWeil.Money.payLeft 37888000000 _ _ _ _ (@HeckeWeil.Money.payLeaf 75776000000 37888000000 _)))
     have q500 := HeckeWeil.Money.payLeft _ _ _ q479 _ (HeckeWeil.Money.payLeft _ _ _ q28 _ q499)
     let q501 := q8 + q69
     have q502 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2626396160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1) _ q156
     have q503 := HeckeWeil.Money.payLeft _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q501 _ q502)
     let q504 := HeckeWeil.Money.scale 2626396160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219153529480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q501 + q28
     have q505 := HeckeWeil.Money.payScale 37888000000 2 (HeckeWeil.Money.scale 2626396160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219077753480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q501 + q28 + q479) (q504 + q479) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q479 _ q503)
     have q506 := HeckeWeil.Money.payLeaf 0 37888000000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q507 := HeckeWeil.Money.payRight _ _ _ q43 _ (HeckeWeil.Money.payRight _ _ _ q46 _ q506)
     have q508 := HeckeWeil.Money.payLeft _ _ _ q478 _ (HeckeWeil.Money.payRight _ _ _ q38 _ q507)
     have q509 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q505 (HeckeWeil.Money.payRight _ _ _ q504 _ q508)
     have q510 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q516 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
     have q520 := fun (q511 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q512 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q514 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q511 :);
       have q515 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
       (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q512 :); have q519 := (fun (q513 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
       have q517 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q516 q513 :);
       have q518 := (HeckeWeil.Money.stepTT _ _ _ q514 (HeckeWeil.Money.stepTT _ _ _ q515 q517) :); (HeckeWeil.Money.crash _ q518 :) :); (HeckeWeil.Money.refuteLt _ _ q519 :)
     have q521 := HeckeWeil.Money.protectCut _ q520 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q522 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q510 2) HeckeWeil.Money.DB.onePos q521
     have q523 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37888000000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 40960000 q63)
     have q524 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 37888000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q523
     have q525 := HeckeWeil.Money.payRight _ _ _ q48 _ (HeckeWeil.Money.payRight _ _ _ q62 _ q524)
     have q526 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2626396160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000844942734158236 1 + (HeckeWeil.Money.scale 37888000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 3788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001219153529480000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q8 + (HeckeWeil.Money.scale 40960000 (Real.log q5) + q11)) + q28) _ q525
     have q534 := fun (q1 : ¬q3 ≤ q4 * (widthV u s / q5)) => have q217 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q216 q1) :); have q218 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.DB.mulNN _ _ q188 q191) q217 :); have q219 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q218) :); have q220 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q174
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q182 q186) q219 :); have q231 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q230 q218) :); have q232 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q186
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q222 q225) (HeckeWeil.Money.weakenEq _ _ q231) :); have q277 := (HeckeWeil.Money.protectCut _ q276 (HeckeWeil.Money.protectCut _ q230 q218) (HeckeWeil.Money.DB.evenNN q14 500) :);
       have q278 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q277) :); have q279 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40960000 _ q236 _ q40 (HeckeWeil.Money.payLeft _ _ _ q173 _ q224))
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q266 q270) q278 :); have q280 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q220 q232) (HeckeWeil.Money.stepLL _ _ _ q263 q279) :); have q281 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ q94 q131) (HeckeWeil.Money.stepLL _ _ _ q169 q280) :); have q305 := (HeckeWeil.Money.protectCut _ q298 (HeckeWeil.Money.protectCut _ q304 q277 q190) :); have q306 := (HeckeWeil.Money.flipEq _ _
       (HeckeWeil.Money.DB.mulLogP _ _ q305) :); have q307 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q292 (HeckeWeil.Money.payLeft _ _ _ q269 _ q293) q306 :); have q316 := (HeckeWeil.Money.DB.mulPP _ _
       (HeckeWeil.Money.DB.evenPos _ 2000 q305) q261 :); have q317 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q316) :); have q318 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q311 q313) q315 q317 :); have q329 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 70 q305) q260 :); have q330 := (HeckeWeil.Money.weakenEq _ _
       (HeckeWeil.Money.DB.mulLogP _ _ q329) :); have q331 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q323 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q326 q328) q330 :); have q332 := (HeckeWeil.Money.stepLL _ _ _ q307
       (HeckeWeil.Money.stepLL _ _ _ q318 q331) :); have q349 := (HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.DB.Same.pos q58 _ (@HeckeWeil.Money.DB.scaleSame 1 0 q58) q329) :); have q350 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q337
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q345 q348) (HeckeWeil.Money.weakenEq _ _ q349) :); have q368 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q5) (HeckeWeil.Money.stepTL _ _ _ q329 q367) :);
       have q369 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q368 q316) :); have q370 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q354 q357) (HeckeWeil.Money.payRight _ _ _ q360 _ q358)
       (HeckeWeil.Money.flipEq _ _ q369) :); have q413 := (HeckeWeil.Money.protectCut _ q409 (HeckeWeil.Money.DB.mulScale 99 0 q10) (HeckeWeil.Money.DB.rpLog _ _ _ q410 q411) q305 q412 :); have q414 := (HeckeWeil.Money.flipEq _ _
       (HeckeWeil.Money.DB.mulLogP _ _ q413) :); have q430 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q376 q381 q414) q429 :); have q431 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.stepLL _ _ _ q350 q370) q430 :); have q475 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q471 q474 (@HeckeWeil.Money.DB.logPosLt _ q44 (HeckeWeil.Money.DB.mulPP _ _ q368 q316) q217) :);
       have q497 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q50) _ _ _ (HeckeWeil.Money.Bridge.right q10) q413 q496 :); have q498 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ q448 _ q477) q482 q497 :); have q527 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.stepTL _ _ _ q329 q367) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le q5 _ q5 _
       (HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q58 (HeckeWeil.Money.NormLemma.qp_nat 1) q365)) (@And.right _ _ (@cells_boundsV u))) :); have q528 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payLeft 40960000 _ q504 _ _ (HeckeWeil.Money.payLeft _ _ _ q28 _ q13)) q526 q527 :); have q529 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q500 q509 q522) q528 :);
       have q530 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q475 q498) q529 :); have q531 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q443 q468) q530 :); have q532 := (HeckeWeil.Money.stepTT _ _ _
       (HeckeWeil.Money.stepLT _ _ _ q332 q431) q531 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q281 q532) :)
     exact @_root_.id (q3 ≤ span c (rowsV u)) (Classical.byContradiction q534))

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
