-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Focus
public import OAI.NumberTheory.ShaFiniteness.Jets.Coarsen

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC Classical

variable {E : Geo} {u : Param} {m d j k : ℕ} {ε R τ : ℝ}

/-- Intermediate cost before relaxing from linear to quadratic in `u.L`. -/
def sharp (u : Param) (n : ℝ) := Real.exp (1e21 * n * u.L)

def mMax (u : Param) := Real.exp (1e18 * u.L)

namespace LocParams


set_option maxHeartbeats 4000000 in
lemma numerics (h : LocParams u d j k ε τ R) (hR : R ≤ 1)
    (hd : d ≤ u.D) (hj : 0 < j) (hm : (m:ℝ) ≤ mMax u)
    (F : Focus E) (hs : F.s ^ 1000 ≤ u.L) (hb : F.b = buffer ε R) :
    ∃ n : ℕ,
      (n * 2 * k : ℝ) ≤ ε * F.r^2 / 8 * (j * (d:ℝ)^2 * k) ∧
      F.error m j k n (j * (d:ℝ)^2 * k) (sharp u (j+k)) ≤ Real.exp (-τ) := by
  obtain ⟨he,he',ht,hR',mesh⟩ := h
  let n := ⌈1e30 * (τ + (j + (k : ℝ)) * u.L)⌉₊
  refine ⟨n, ?_, ?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
     let q4 := HeckeWeil.Money.scale 80274842000000000000000000000000000000 τ
     let q5 := Real.log (Nat.cast (Param.r u))
     let q6 : ℝ := Nat.cast j + Nat.cast k
     let q7 := q5 * q6
     have q8 := HeckeWeil.Money.payLeaf 0 8027484200000000000000000000000000000000 q7
     have q9 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40137421 1) _ (HeckeWeil.Money.payRight _ _ _ q4 _ q8)
     let q10 := HeckeWeil.Money.NormLemma.qp 99 0 * q7
     let q11 := HeckeWeil.Money.scale 80274842000000000000000000000000000000 q10
     let q12 := τ + q10
     let q13 := HeckeWeil.Money.scale 80274842000000000000000000000000000000 q12
     let q14 := HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0 * q12
     let q15 := q13 + HeckeWeil.Money.scale 80274842 q14
     let q16 := q11 + q15
     let q17 := -q14
     let q18 : ℝ := Int.cast ⌊q17⌋
     let q19 := HeckeWeil.Money.scale 40137421 q18
     let q20 := -q18
     let q21 := HeckeWeil.Money.scale 40137421 q20
     let q22 := max q20 0
     let q23 := HeckeWeil.Money.scale 40137421 q22
     let q24 := q21 + q23
     let q25 := q19 + q24
     let q26 := Real.log q5
     let q27 := HeckeWeil.Money.scale 60000 q26
     let q28 := Real.log q7
     let q29 := HeckeWeil.Money.scale 35000 q28
     let q30 := q27 + q29
     let q31 := HeckeWeil.Money.scale 58310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 120000 (Real.log 1) + q30
     let q32 := q25 + q31
     have q33 := HeckeWeil.Money.payLeft _ _ _ q32 _ (HeckeWeil.Money.payLeft _ _ _ q16 _ q9)
     let q34 := Real.log q6
     let q35 := HeckeWeil.Money.scale 35000 q34
     let q36 := Real.log q10
     let q37 := HeckeWeil.Money.scale 35000 q36
     let q38 := q35 + (q37 + HeckeWeil.Money.scale 60000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
     let q39 := Real.log q14
     let q40 := HeckeWeil.Money.scale 10000 q39
     let q41 := Real.log q12
     let q42 : ℝ := Nat.cast d ^ 2
     let q43 := Real.log q42
     let q44 := HeckeWeil.Money.scale 25000 q43
     let q45 := HeckeWeil.Money.scale 35000 q41 + q44
     let q46 := q38 + (q40 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0)) + q45)
     let q47 := Focus.s F ^ 40
     let q48 := Real.log q47
     let q49 := HeckeWeil.Money.scale 50000 q48
     let q50 := Real.log (Focus.s F)
     let q51 := Real.log q47⁻¹
     let q52 := HeckeWeil.Money.scale 50000 q51
     let q53 := HeckeWeil.Money.scale 60000000 q50 + q52
     let q54 := q49 + q53
     let q55 := q47⁻¹ * F.b
     let q56 := Real.log q55
     let q57 := HeckeWeil.Money.scale 50000 q56
     let q58 := Real.log F.b
     let q59 := HeckeWeil.Money.scale 50000 q58
     let q60 := Real.log (q55 ^ 2)
     let q61 := Real.log (Nat.cast k * Nat.cast j)
     let q62 := HeckeWeil.Money.scale 25000 q61
     let q63 := HeckeWeil.Money.scale 25000 q60 + q62
     let q64 := q57 + q59 + q63
     let q65 := q54 + q64
     let q66 := q46 + q65
     let q67 := Real.log (Nat.cast k)
     let q68 := HeckeWeil.Money.scale 25000 q67
     let q69 := Real.log (Nat.cast j)
     let q70 := Real.log (ε * (Nat.cast k * Nat.cast j))
     let q71 := HeckeWeil.Money.scale 25000 q70
     let q72 := HeckeWeil.Money.scale 60000 q69 + q71
     let q73 := q68 + q72
     let q74 := q55 ^ 2 * (ε * (Nat.cast k * Nat.cast j))
     let q75 := Real.log q74
     let q76 := HeckeWeil.Money.scale 25000 q75
     let q77 := HeckeWeil.Money.scale 75000 (Real.log ε) + q76
     let q78 := q42 * q74
     let q79 := Real.log q78
     let q80 := HeckeWeil.Money.scale 25000 q79
     let q81 := Real.log (HeckeWeil.Money.NormLemma.qp 0 7 * q78)
     let q82 := q80 + HeckeWeil.Money.scale 25000 q81
     let q83 := q77 + q82
     let q84 := q73 + q83
     let q85 := q22 * Nat.cast k
     let q86 := Real.log q85
     let q87 := HeckeWeil.Money.scale 25000 q86
     let q88 := Real.log q22
     let q89 := HeckeWeil.Money.scale 35000 q88
     let q90 := q87 + q89
     let q91 := HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7)) + q90
     let q92 := HeckeWeil.Money.NormLemma.qp 1 0 * q85
     let q93 := Real.log q92
     let q94 := HeckeWeil.Money.scale 25000 q93
     let q95 := q12 * q5
     let q96 := Real.log q95
     let q97 := HeckeWeil.Money.scale 25000 q96
     let q98 := q94 + q97
     let q99 := Real.log (HeckeWeil.Money.NormLemma.qp 99 0 * q95)
     let q100 := HeckeWeil.Money.scale 25000 q99
     let q101 := Real.log (R ^ 2)
     let q102 := q100 + HeckeWeil.Money.scale 25000 q101
     let q103 := q98 + q102
     let q104 := Real.log (ε ^ 3)
     let q105 := q42 * Nat.cast j
     let q106 := Real.log q105
     let q107 := HeckeWeil.Money.scale 25000 q106
     let q108 := HeckeWeil.Money.scale 25000 q104 + q107
     let q109 := HeckeWeil.Money.scale 50000 (Real.log R) + q108
     let q110 := ε ^ 3 * q105
     let q111 := Real.log q110
     let q112 := HeckeWeil.Money.scale 25000 q111
     let q113 := R ^ 2 * q110
     let q114 := Real.log q113
     let q115 := q112 + HeckeWeil.Money.scale 25000 q114
     let q116 := Real.log (R * ε)
     let q117 := HeckeWeil.Money.scale 50000 q116
     let q118 := Real.log (HeckeWeil.Money.NormLemma.qp 0 999999 * (R * ε))
     let q119 := q117 + HeckeWeil.Money.scale 50000 q118
     let q120 := q115 + q119
     let q121 := Real.log (Focus.s F ^ 1000)
     let q122 := HeckeWeil.Money.NormLemma.qp 99 0 * q5
     let q123 := Real.log q122
     let q124 := HeckeWeil.Money.scale 60000 q123
     let q125 := HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 60000 q121 + q124) + (HeckeWeil.Money.scale 25000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0))))
     let q126 := q109 + q120 + q125
     let q127 := q84 + (q91 + q103) + q126
     have q128 := HeckeWeil.Money.payLeft _ _ _ q127 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q33)
     let q129 := HeckeWeil.Money.scale 0 q7
     let q130 := q4 + q129
     let q131 := HeckeWeil.Money.scale 40137421 1 + q130
     let q132 := q131 + q16 + q32 + q66 + q127
     let q133 := q4 + HeckeWeil.Money.scale 8027484200000000000000000000000000000000 q7
     let q134 := HeckeWeil.Money.scale 40137421 1 + q133 + q16
     let q135 := q134 + q32 + q66
     have q136 := HeckeWeil.Money.payScale 80274842000000000000000000000000000000 100 q132 (q135 + q127) q7 q128
     have q137 := HeckeWeil.Money.payLeft _ _ _ q32 _ (@HeckeWeil.Money.payRight 80274842000000000000000000000000000000 q16 _ q131 q10 (@HeckeWeil.Money.payLeft 80274842000000000000000000000000000000 q11 _ q15 q10
       (@HeckeWeil.Money.payLeaf 80274842000000000000000000000000000000 80274842000000000000000000000000000000 q10)))
     have q138 := HeckeWeil.Money.payLeft _ _ _ q127 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q137)
     have q139 := HeckeWeil.Money.payScale 80274842000000000000000000000000000000 1 q132 (q131 + (HeckeWeil.Money.scale 160549684000000000000000000000000000000 q10 + q15) + q32 + q66 + q127) q10 q138
     have q140 := HeckeWeil.Money.payLe _ _ _ _ _ _ q136 q139 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.mulScale 99 0 q7))
     have q141 := HeckeWeil.Money.payLeaf 0 80274842000000000000000000000000000000 τ
     have q142 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40137421 1) _ (HeckeWeil.Money.payLeft _ _ _ q129 _ q141)
     have q143 := HeckeWeil.Money.payLeft _ _ _ q32 _ (HeckeWeil.Money.payLeft _ _ _ q16 _ q142)
     have q144 := HeckeWeil.Money.payLeft _ _ _ q127 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q143)
     let q145 := HeckeWeil.Money.scale 0 τ + q129
     let q146 := HeckeWeil.Money.scale 40137421 1 + q145
     have q147 := HeckeWeil.Money.payRight _ _ _ q146 _ (@HeckeWeil.Money.payRight 80274842000000000000000000000000000000 q15 _ q11 q12 (@HeckeWeil.Money.payLeft 80274842000000000000000000000000000000 q13 _ _ q12
       (@HeckeWeil.Money.payLeaf 80274842000000000000000000000000000000 80274842000000000000000000000000000000 q12)))
     have q148 := HeckeWeil.Money.payLeft _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q147)
     have q149 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q12)
     have q150 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q144 q138) (HeckeWeil.Money.payLeft _ _ _ q127 _ q148) q149
     have q151 := HeckeWeil.Money.payRight _ _ _ q146 _ (@HeckeWeil.Money.payRight 80274842 q15 _ q11 q14 (@HeckeWeil.Money.payRight 80274842 _ _ q13 q14 (@HeckeWeil.Money.payLeaf 80274842 80274842 q14)))
     have q152 := HeckeWeil.Money.payLeft _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q151)
     let q153 := q11 + (q13 + HeckeWeil.Money.scale 160549684 q14)
     let q154 := q146 + q153
     have q155 := HeckeWeil.Money.payScale 80274842 1 (q146 + q16 + q32 + q66 + q127) (q154 + q32 + q66 + q127) q14 (HeckeWeil.Money.payLeft _ _ _ q127 _ q152)
     have q156 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 80274842 1000000000000000000000000000000 _ _ q12 (HeckeWeil.Money.payLeft _ _ _ q127 _ q148)) q155 (@HeckeWeil.Money.flipEq _ _
       (@HeckeWeil.Money.DB.mulScale 999999999999999999999999999999 0 q12))
     have q157 := HeckeWeil.Money.stepLL _ _ _ q140 (HeckeWeil.Money.stepLL _ _ _ q150 q156)
     have q158 := HeckeWeil.Money.payRight _ _ _ q19 _ (@HeckeWeil.Money.payLeft 40137421 _ q21 q23 q20 (@HeckeWeil.Money.payLeaf 0 40137421 q20))
     have q159 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payLeft _ _ _ q31 _ q158)
     have q160 := HeckeWeil.Money.payLeft _ _ _ q127 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q159)
     let q161 := HeckeWeil.Money.scale 0 q20
     let q162 := q161 + q23
     have q163 := HeckeWeil.Money.payLeft _ _ _ q162 _ (HeckeWeil.Money.payLeaf 0 40137421 q18)
     have q164 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payLeft _ _ _ q31 _ q163)
     have q165 := HeckeWeil.Money.payLeft _ _ _ q127 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q164)
     have q166 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q20)
     have q167 := HeckeWeil.Money.payLe _ _ _ _ _ _ q160 (HeckeWeil.Money.payNeg _ _ _ _ q165) q166
     have q168 := HeckeWeil.Money.payRight _ _ _ q46 _ (@HeckeWeil.Money.payLeft 50000 _ q54 q64 q48 (@HeckeWeil.Money.payLeft 50000 _ q49 q53 q48 (@HeckeWeil.Money.payLeaf 0 50000 q48)))
     let q169 := HeckeWeil.Money.scale 0 q18
     let q170 := q169 + q162
     let q171 := q154 + (q170 + q31)
     have q172 := HeckeWeil.Money.payLeft _ _ _ q127 _ (HeckeWeil.Money.payRight _ _ _ q171 _ q168)
     have q173 := HeckeWeil.Money.payLeft _ _ _ q52 _ (HeckeWeil.Money.payLeaf 60000000 2000000 q50)
     let q174 := HeckeWeil.Money.scale 0 q48
     have q175 := HeckeWeil.Money.payLeft _ _ _ q64 _ (HeckeWeil.Money.payRight _ _ _ q174 _ q173)
     have q176 := HeckeWeil.Money.payRight _ _ _ q171 _ (HeckeWeil.Money.payRight _ _ _ q46 _ q175)
     let q177 := HeckeWeil.Money.scale 62000000 q50
     let q178 := q177 + q52
     have q179 := HeckeWeil.Money.payScale 50000 40 (q171 + (q46 + (q174 + q53 + q64)) + q127) (q171 + (q46 + (q174 + q178 + q64)) + q127) q50 (HeckeWeil.Money.payLeft _ _ _ q127 _ q176)
     have q180 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (Focus.s F) 40)
     have q181 := HeckeWeil.Money.payLeft _ _ _ q178 _ (HeckeWeil.Money.payLeaf 0 50000 q48)
     have q182 := HeckeWeil.Money.payLeft 50000 (q174 + q178) (q49 + q178) q64 q48 q181
     have q183 := HeckeWeil.Money.payRight _ _ _ q171 _ (HeckeWeil.Money.payRight _ _ _ q46 _ q182)
     have q184 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q183)
     have q185 := HeckeWeil.Money.payRight _ _ _ q177 _ (HeckeWeil.Money.payLeaf 50000 50000 q51)
     have q186 := HeckeWeil.Money.payLeft _ _ _ q64 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q185)
     have q187 := HeckeWeil.Money.payRight _ _ _ q171 _ (HeckeWeil.Money.payRight _ _ _ q46 _ q186)
     have q188 := HeckeWeil.Money.payLe _ _ _ _ _ _ q184 (HeckeWeil.Money.payLeft _ _ _ q127 _ q187) (HeckeWeil.Money.flipEq _ _ (Real.log_inv q47))
     have q189 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q172 q179 q180) q188
     have q190 := HeckeWeil.Money.stepLL _ _ _ q157 (HeckeWeil.Money.stepLL _ _ _ q167 q189)
     have q191 := HeckeWeil.Money.payLeft _ _ _ q59 _ (HeckeWeil.Money.payLeaf 0 50000 q56)
     let q192 := HeckeWeil.Money.scale 100000 q51
     let q193 := q49 + (q177 + q192)
     have q194 := HeckeWeil.Money.payRight _ _ _ q193 _ (HeckeWeil.Money.payLeft _ _ _ q63 _ q191)
     have q195 := HeckeWeil.Money.payRight _ _ _ q171 _ (HeckeWeil.Money.payRight _ _ _ q46 _ q194)
     let q196 := HeckeWeil.Money.scale 0 q56
     let q197 := q196 + q59
     have q198 := HeckeWeil.Money.payScale 25000 2 (q171 + (q46 + (q193 + (q197 + q63))) + q127) (q171 + (q46 + (q193 + q64)) + q127) q56 (HeckeWeil.Money.payLeft _ _ _ q127 _ q195)
     have q199 := HeckeWeil.Money.payRight _ _ _ q193 _ (@HeckeWeil.Money.payRight 25000 q63 _ q197 q60 (@HeckeWeil.Money.payLeft 25000 _ _ q62 q60 (@HeckeWeil.Money.payLeaf 25000 25000 q60)))
     have q200 := HeckeWeil.Money.payRight _ _ _ q171 _ (HeckeWeil.Money.payRight _ _ _ q46 _ q199)
     have q201 := HeckeWeil.Money.payLe _ _ _ _ _ _ q198 (HeckeWeil.Money.payLeft _ _ _ q127 _ q200) (@HeckeWeil.Money.flipEq q60 _ (@HeckeWeil.Money.DB.powLog q55 2))
     have q202 := HeckeWeil.Money.payRight _ _ _ q91 _ (@HeckeWeil.Money.payRight 25000 _ q102 q98 q101 (@HeckeWeil.Money.payRight 25000 _ _ q100 q101 (@HeckeWeil.Money.payLeaf 0 25000 q101)))
     have q203 := HeckeWeil.Money.payLeft _ _ _ q126 _ (HeckeWeil.Money.payRight _ _ _ q84 _ q202)
     let q204 := HeckeWeil.Money.scale 50000 q60 + q62
     let q205 := q197 + q204
     let q206 := q171 + (q46 + (q193 + q205))
     have q207 := HeckeWeil.Money.payLeft _ _ _ q125 _ (@HeckeWeil.Money.payLeft 50000 q109 _ q120 _ (@HeckeWeil.Money.payLeft 50000 _ _ q108 _ (@HeckeWeil.Money.payLeaf 50000 50000 _)))
     let q208 := HeckeWeil.Money.scale 0 q101
     let q209 := q100 + q208
     let q210 := q98 + q209
     let q211 := q91 + q210
     let q212 := q84 + q211
     have q213 := HeckeWeil.Money.payRight _ _ _ q206 _ (HeckeWeil.Money.payRight _ _ _ q212 _ q207)
     have q214 := HeckeWeil.Money.payScale 25000 2 (q206 + (q212 + q126)) (q206 + (q212 + (HeckeWeil.Money.scale 100000 (Real.log R) + q108 + q120 + q125))) (Real.log R) q213
     have q215 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog R 2)
     have q216 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q206 _ q203) q214 q215
     have q217 := HeckeWeil.Money.payLeft _ _ _ q107 _ (HeckeWeil.Money.payLeaf 0 25000 q104)
     have q218 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100000 (Real.log R)) _ q217
     have q219 := HeckeWeil.Money.payLeft _ _ _ q125 _ (HeckeWeil.Money.payLeft _ _ _ q120 _ q218)
     have q220 := HeckeWeil.Money.payRight _ _ _ q206 _ (HeckeWeil.Money.payRight _ _ _ q212 _ q219)
     have q221 := HeckeWeil.Money.payRight _ _ _ q73 _ (@HeckeWeil.Money.payLeft 75000 q77 _ q82 _ (@HeckeWeil.Money.payLeft 75000 _ _ q76 _ (@HeckeWeil.Money.payLeaf 75000 75000 _)))
     let q222 := HeckeWeil.Money.scale 0 q104 + q107
     let q223 := HeckeWeil.Money.scale 100000 (Real.log R) + q222 + q120
     let q224 := q223 + q125
     have q225 := HeckeWeil.Money.payLeft _ _ _ q224 _ (HeckeWeil.Money.payLeft _ _ _ q211 _ q221)
     let q226 := q73 + (HeckeWeil.Money.scale 150000 (Real.log ε) + q76 + q82)
     let q227 := q226 + q211
     let q228 := q227 + q224
     let q229 := q206 + q228
     have q230 := HeckeWeil.Money.payScale 25000 3 (q206 + (q212 + q224)) q229 (Real.log ε) (HeckeWeil.Money.payRight _ _ _ q206 _ q225)
     have q231 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog ε 3)
     have q232 := HeckeWeil.Money.stepLL _ _ _ q216 (HeckeWeil.Money.payLe _ _ _ _ _ _ q220 q230 q231)
     have q233 := HeckeWeil.Money.payLeft _ _ _ q192 _ (HeckeWeil.Money.payLeaf 2000000 60000000 q50)
     have q234 := HeckeWeil.Money.payLeft _ _ _ q205 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q233)
     have q235 := HeckeWeil.Money.payRight _ _ _ q171 _ (HeckeWeil.Money.payRight _ _ _ q46 _ q234)
     let q236 := HeckeWeil.Money.scale 2000000 q50
     let q237 := q49 + (q236 + q192)
     let q238 := q237 + q205
     let q239 := q46 + q238
     let q240 := q171 + q239
     have q241 := HeckeWeil.Money.payScale 60000 1000 (q240 + q228) q229 q50 (HeckeWeil.Money.payLeft _ _ _ q228 _ q235)
     have q242 := HeckeWeil.Money.payLeft _ _ _ q124 _ (HeckeWeil.Money.payLeaf 60000 60000 q121)
     have q243 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ q242
     have q244 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 50000
       (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0)))) _ q243
     have q245 := HeckeWeil.Money.payRight _ _ _ q227 _ (HeckeWeil.Money.payRight _ _ _ q223 _ q244)
     have q246 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (Focus.s F) 1000)
     have q247 := HeckeWeil.Money.payLe _ _ _ _ _ _ q241 (HeckeWeil.Money.payRight _ _ _ q240 _ q245) q246
     have q248 := HeckeWeil.Money.payLeaf 120000 60000 (Real.log 1)
     have q249 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q248
     have q250 := HeckeWeil.Money.payRight _ _ _ q170 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q249)
     have q251 := HeckeWeil.Money.payLeft _ _ _ q239 _ (HeckeWeil.Money.payRight _ _ _ q154 _ q250)
     let q252 := HeckeWeil.Money.scale 120000 q121
     let q253 := q252 + q124
     let q254 := HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + q253
     let q255 := q254 + (HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 50000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0))))
     have q256 := HeckeWeil.Money.payLeft _ _ _ (q227 + (q223 + q255)) _ q251
     have q257 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 60000 _) q256 (HeckeWeil.Money.flipEq _ _ Real.log_one)
     have q258 := HeckeWeil.Money.payLeaf 155000 25000 (Real.log 1)
     have q259 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q258
     have q260 := HeckeWeil.Money.payRight _ _ _ q170 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q259)
     have q261 := HeckeWeil.Money.payLeft _ _ _ q239 _ (HeckeWeil.Money.payRight _ _ _ q154 _ q260)
     let q262 := q223 + (q254 + (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 50000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0)))))
     have q263 := HeckeWeil.Money.payLeft _ _ _ (q227 + q262) _ q261
     have q264 := HeckeWeil.Money.payLeaf 25000 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))
     have q265 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q264
     have q266 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0))) _ q265
     have q267 := HeckeWeil.Money.payRight _ _ _ q223 _ (HeckeWeil.Money.payRight _ _ _ q254 _ q266)
     have q268 := HeckeWeil.Money.payRight _ _ _ (q154 + (q170 + (HeckeWeil.Money.scale 58310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 180000 (Real.log 1) + q30)) + q239) _
       (HeckeWeil.Money.payRight _ _ _ q227 _ q267)
     have q269 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q263 (HeckeWeil.Money.payNeg _ _ _ _ q268)
     have q270 := HeckeWeil.Money.payRight _ _ _ q226 _ (@HeckeWeil.Money.payLeft 25000 q91 _ q210 _ (@HeckeWeil.Money.payLeft 25000 _ _ q90 _ (@HeckeWeil.Money.payLeaf 25000 25000 _)))
     let q271 := q154 + (q170 + (HeckeWeil.Money.scale 58310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 155000 (Real.log 1) + q30)) + q239
     have q272 := HeckeWeil.Money.payRight _ _ _ q271 _ (HeckeWeil.Money.payLeft _ _ _ q262 _ q270)
     have q273 := HeckeWeil.Money.payLe _ _ _ _ _ _ q269 q272 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 7))
     have q274 := HeckeWeil.Money.payLeaf 105000 50000 (Real.log 1)
     have q275 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q274
     have q276 := HeckeWeil.Money.payRight _ _ _ q170 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q275)
     have q277 := HeckeWeil.Money.payLeft _ _ _ q239 _ (HeckeWeil.Money.payRight _ _ _ q154 _ q276)
     let q278 := HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7)) + q90
     let q279 := q278 + q210
     let q280 := q226 + q279
     have q281 := HeckeWeil.Money.payLeft _ _ _ (q280 + (q223 + (q254 + (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 100000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0))))))) _ q277
     have q282 := HeckeWeil.Money.payLeaf 50000 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))
     have q283 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))) _ q282
     have q284 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0))) _ q283
     have q285 := HeckeWeil.Money.payRight _ _ _ q223 _ (HeckeWeil.Money.payRight _ _ _ q254 _ q284)
     have q286 := HeckeWeil.Money.payRight _ _ _ q271 _ (HeckeWeil.Money.payRight _ _ _ q280 _ q285)
     have q287 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q281 (HeckeWeil.Money.payNeg _ _ _ _ q286)
     have q288 := HeckeWeil.Money.payLeaf 50000 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
     have q289 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 100000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 50000
       (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q253 _ q288)
     have q290 := HeckeWeil.Money.payRight _ _ _ q280 _ (HeckeWeil.Money.payRight _ _ _ q223 _ q289)
     let q291 := q154 + (q170 + (HeckeWeil.Money.scale 58310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 105000 (Real.log 1) + q30)) + q239
     have q292 := HeckeWeil.Money.payLe _ _ _ _ _ _ q287 (HeckeWeil.Money.payRight _ _ _ q291 _ q290) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 999999))
     have q293 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q247 q257) (HeckeWeil.Money.stepLL _ _ _ q273 q292)
     have q294 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q201 q232) q293
     let q295 := HeckeWeil.Money.scale 100000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + q253
     have q296 := HeckeWeil.Money.payRight _ _ _ q223 _ (HeckeWeil.Money.payRight _ _ _ q295 _ q284)
     have q297 := HeckeWeil.Money.payRight _ _ _ q291 _ (HeckeWeil.Money.payRight _ _ _ q280 _ q296)
     have q298 := HeckeWeil.Money.payLeaf 58310000 300000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q299 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 105000 (Real.log 1)) _ q298
     have q300 := HeckeWeil.Money.payRight _ _ _ q170 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q299)
     have q301 := HeckeWeil.Money.payLeft _ _ _ q239 _ (HeckeWeil.Money.payRight _ _ _ q154 _ q300)
     let q302 := q280 + (q223 + (q295 + (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 50000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0))))))
     let q303 := q154 + (q170 + (HeckeWeil.Money.scale 58610000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 105000 (Real.log 1) + q30)) + q239
     have q304 := HeckeWeil.Money.payScale 50000 6 (q291 + q302) (q303 + q302) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q302 _ q301)
     have q305 := HeckeWeil.Money.payLeaf 50000 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
     have q306 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0))) _ q305
     have q307 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q306
     have q308 := HeckeWeil.Money.payRight _ _ _ q223 _ (HeckeWeil.Money.payRight _ _ _ q295 _ q307)
     have q309 := HeckeWeil.Money.payRight _ _ _ q303 _ (HeckeWeil.Money.payRight _ _ _ q280 _ q308)
     have q310 := HeckeWeil.Money.payLe _ _ _ _ _ _ q297 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q304 q309) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 999999 1 6 15624 rfl))
     have q311 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0))) _ q265
     have q312 := HeckeWeil.Money.payRight _ _ _ q223 _ (HeckeWeil.Money.payRight _ _ _ q295 _ q311)
     have q313 := HeckeWeil.Money.payRight _ _ _ q303 _ (HeckeWeil.Money.payRight _ _ _ q280 _ q312)
     have q314 := HeckeWeil.Money.payLeaf 58610000 75000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q315 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 105000 (Real.log 1)) _ q314
     have q316 := HeckeWeil.Money.payRight _ _ _ q170 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q315)
     have q317 := HeckeWeil.Money.payLeft _ _ _ q239 _ (HeckeWeil.Money.payRight _ _ _ q154 _ q316)
     let q318 := q280 + (q223 + (q295 + (HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 100000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0))))))
     have q319 := HeckeWeil.Money.payScale 25000 3 (q303 + q318) (q154 + (q170 + (HeckeWeil.Money.scale 58685000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 105000 (Real.log 1) + q30)) + q239 + q318) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q318 _ q317)
     have q320 := HeckeWeil.Money.payLeaf 105000 25000 (Real.log 1)
     have q321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58685000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q320
     have q322 := HeckeWeil.Money.payRight _ _ _ q170 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q321)
     have q323 := HeckeWeil.Money.payLeft _ _ _ q239 _ (HeckeWeil.Money.payRight _ _ _ q154 _ q322)
     have q324 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q319 (HeckeWeil.Money.payLeft _ _ _ q318 _ q323)
     have q325 := HeckeWeil.Money.payLe _ _ _ _ _ _ q313 q324 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 7 1 3 0 rfl))
     have q326 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0))) _ q305
     have q327 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q326
     have q328 := HeckeWeil.Money.payRight _ _ _ q223 _ (HeckeWeil.Money.payRight _ _ _ q295 _ q327)
     let q329 := q154 + (q170 + (HeckeWeil.Money.scale 58685000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 130000 (Real.log 1) + q30))
     let q330 := q329 + q239
     have q331 := HeckeWeil.Money.payRight _ _ _ q330 _ (HeckeWeil.Money.payRight _ _ _ q280 _ q328)
     let q332 := q280 + (q223 + (q295 + (HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 50000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0))))))
     have q333 := HeckeWeil.Money.payScale 10000 5 (q330 + q332) (q330 + (q280 + (q223 + (q295 + (HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 100000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0)))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) q331
     have q334 := HeckeWeil.Money.payLeaf 0 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0))
     have q335 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q334
     have q336 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q335
     have q337 := HeckeWeil.Money.payRight _ _ _ q223 _ (HeckeWeil.Money.payRight _ _ _ q295 _ q336)
     have q338 := HeckeWeil.Money.payRight _ _ _ q330 _ (HeckeWeil.Money.payRight _ _ _ q280 _ q337)
     have q339 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0))
     have q340 := HeckeWeil.Money.payLeft _ _ _ q45 _ (HeckeWeil.Money.payRight _ _ _ q40 _ q339)
     have q341 := HeckeWeil.Money.payLeft _ _ _ q238 _ (HeckeWeil.Money.payRight _ _ _ q38 _ q340)
     have q342 := HeckeWeil.Money.payLeft _ _ _ q332 _ (HeckeWeil.Money.payRight _ _ _ q329 _ q341)
     have q343 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q333 q338) q342 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 999999999999999999999999999999 15624 5 1073741823 rfl))
     have q344 := HeckeWeil.Money.stepLL _ _ _ q310 (HeckeWeil.Money.stepLL _ _ _ q325 q343)
     have q345 := HeckeWeil.Money.payLeaf 58385000 300000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q346 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120000 (Real.log 1)) _ q345
     have q347 := HeckeWeil.Money.payRight _ _ _ q170 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q346)
     let q348 := q40 + HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0))
     let q349 := q348 + q45
     let q350 := q38 + q349 + q238
     have q351 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payRight _ _ _ q154 _ q347)
     let q352 := q154 + (q170 + (HeckeWeil.Money.scale 58385000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 120000 (Real.log 1) + q30))
     let q353 := q352 + q350
     have q354 := HeckeWeil.Money.payScale 10000 30 (q353 + q332) (q154 + (q170 + (HeckeWeil.Money.scale 58685000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 120000 (Real.log 1) + q30)) + q350 + q332) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q332 _ q351)
     have q355 := HeckeWeil.Money.payLeaf 120000 10000 (Real.log 1)
     have q356 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58685000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q355
     have q357 := HeckeWeil.Money.payRight _ _ _ q170 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q356)
     have q358 := HeckeWeil.Money.payLeft _ _ _ q350 _ (HeckeWeil.Money.payRight _ _ _ q154 _ q357)
     have q359 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q354 (HeckeWeil.Money.payLeft _ _ _ q332 _ q358)
     have q360 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q334
     have q361 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q360
     have q362 := HeckeWeil.Money.payRight _ _ _ q223 _ (HeckeWeil.Money.payRight _ _ _ q295 _ q361)
     have q363 := HeckeWeil.Money.payRight _ _ _ q353 _ (HeckeWeil.Money.payRight _ _ _ q280 _ q362)
     have q364 := HeckeWeil.Money.payLe _ _ _ _ _ _ q359 q363 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 1073741823 1 30 0 rfl))
     have q365 := HeckeWeil.Money.payLeft _ _ _ q222 _ (HeckeWeil.Money.payLeaf 50000 50000 (Real.log R))
     let q366 := q295 + (HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 50000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0))))
     have q367 := HeckeWeil.Money.payLeft _ _ _ q366 _ (HeckeWeil.Money.payLeft _ _ _ q120 _ q365)
     let q368 := HeckeWeil.Money.scale 100000 (Real.log ε) + q76 + q82
     let q369 := q73 + q368
     let q370 := q369 + q279
     have q371 := HeckeWeil.Money.payRight _ _ _ q353 _ (HeckeWeil.Money.payRight _ _ _ q370 _ q367)
     have q372 := HeckeWeil.Money.payLeaf 100000 50000 (Real.log ε)
     have q373 := HeckeWeil.Money.payLeft _ _ _ q82 _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q372)
     have q374 := HeckeWeil.Money.payLeft _ _ _ q279 _ (HeckeWeil.Money.payRight _ _ _ q73 _ q373)
     have q375 := HeckeWeil.Money.payLeft _ _ _ (q223 + q366) _ q374
     have q376 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q371 (HeckeWeil.Money.payRight _ _ _ q353 _ q375)
     let q377 := HeckeWeil.Money.scale 50000 (Real.log R) + q222
     have q378 := HeckeWeil.Money.payRight _ _ _ q377 _ (@HeckeWeil.Money.payRight 50000 q119 _ q115 q116 (@HeckeWeil.Money.payLeft 50000 q117 _ _ q116 (@HeckeWeil.Money.payLeaf 50000 50000 q116)))
     have q379 := HeckeWeil.Money.payRight _ _ _ q370 _ (HeckeWeil.Money.payLeft _ _ _ q366 _ q378)
     have q380 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ hR' he)
     have q381 := HeckeWeil.Money.payLe _ _ _ _ _ _ q376 (HeckeWeil.Money.payRight _ _ _ q353 _ q379) (HeckeWeil.Money.flipEq _ _ q380)
     have q382 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 50000
       (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q253 _ q288)
     have q383 := HeckeWeil.Money.payRight _ _ _ (q377 + q120) _ q382
     have q384 := HeckeWeil.Money.payRight _ _ _ q353 _ (HeckeWeil.Money.payRight _ _ _ q370 _ q383)
     have q385 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q384 (HeckeWeil.Money.payRight _ _ _ q353 _ q379)
     have q386 := HeckeWeil.Money.payRight _ _ _ q377 _ (@HeckeWeil.Money.payRight 50000 q119 _ q115 q118 (@HeckeWeil.Money.payRight 50000 _ _ q117 q118 (@HeckeWeil.Money.payLeaf 50000 50000 q118)))
     have q387 := HeckeWeil.Money.payRight _ _ _ q370 _ (HeckeWeil.Money.payLeft _ _ _ q255 _ q386)
     have q388 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 999999 (R * ε)) (HeckeWeil.Money.DB.mulPP _ _ hR' he)
     have q389 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q388)
     have q390 := HeckeWeil.Money.payLe _ _ _ _ _ _ q385 (HeckeWeil.Money.payRight _ _ _ q353 _ q387) q389
     have q391 := HeckeWeil.Money.stepLL _ _ _ q364 (HeckeWeil.Money.stepLL _ _ _ q381 q390)
     have q392 := HeckeWeil.Money.payRight _ _ _ q252 _ (HeckeWeil.Money.payLeaf 0 60000 q123)
     have q393 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ q392
     have q394 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 50000
       (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0)))) _ q393
     let q395 := q117 + HeckeWeil.Money.scale 100000 q118
     let q396 := q377 + (q115 + q395)
     have q397 := HeckeWeil.Money.payRight _ _ _ q370 _ (HeckeWeil.Money.payRight _ _ _ q396 _ q394)
     have q398 := HeckeWeil.Money.payLeaf 60000 60000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have q399 := HeckeWeil.Money.payRight _ _ _ q35 _ (HeckeWeil.Money.payRight _ _ _ q37 _ q398)
     have q400 := HeckeWeil.Money.payLeft _ _ _ q238 _ (HeckeWeil.Money.payLeft _ _ _ q349 _ q399)
     let q401 := HeckeWeil.Money.scale 0 q123
     let q402 := HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (q252 + q401) + (HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0))))
     let q403 := q396 + q402
     let q404 := q370 + q403
     have q405 := HeckeWeil.Money.payLeft _ _ _ q404 _ (HeckeWeil.Money.payRight _ _ _ q352 _ q400)
     have q406 := HeckeWeil.Money.payLeft _ _ _ q29 _ (HeckeWeil.Money.payLeaf 60000 60000 q26)
     have q407 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58385000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 120000 (Real.log 1)) _ q406
     have q408 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payRight _ _ _ q170 _ q407)
     let q409 := q37 + HeckeWeil.Money.scale 120000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let q410 := q35 + q409 + q349
     have q411 := HeckeWeil.Money.payLeft _ _ _ (q410 + q238) _ q408
     have q412 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q405 (HeckeWeil.Money.payLeft _ _ _ q404 _ q411)
     have q413 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Focus.s F))
     have q414 := HeckeWeil.Money.Translate.yes _ _ q413 (@Focus.two E F)
     have q415 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0) q414
     have q416 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Focus.s F)) (HeckeWeil.Money.NormLemma.qp_nat 999)
     have q417 := HeckeWeil.Money.NormLemma.tr _ _ _ q416 (HeckeWeil.Money.NormLemma.rpnat (Focus.s F) 999)
     have q418 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Focus.s F) 1000) q417
     have q419 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.NormLemma.qp_nat 99)
     have q420 := HeckeWeil.Money.NormLemma.ticomm q5 (HeckeWeil.Money.NormLemma.qp 99 0)
     have q421 := HeckeWeil.Money.Translate.r_le _ (Param.L u) _ _ q418 (HeckeWeil.Money.NormLemma.tr _ _ _ q419 q420)
     have q422 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 1000 q415) (HeckeWeil.Money.Translate.yes _ _ q421 hs)
     have q423 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q422)
     have q424 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q353 _ q397) q412 q423
     have q425 := HeckeWeil.Money.payRight _ _ _ q236 _ (HeckeWeil.Money.payLeaf 50000 50000 q51)
     let q426 := HeckeWeil.Money.scale 0 q58
     have q427 := HeckeWeil.Money.payLeft _ _ _ (q196 + q426 + q204) _ (HeckeWeil.Money.payRight _ _ _ q49 _ q425)
     let q428 := q154 + (q170 + (HeckeWeil.Money.scale 58385000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 120000 (Real.log 1) + (HeckeWeil.Money.scale 120000 q26 + q29)))
     have q429 := HeckeWeil.Money.payRight _ _ _ q428 _ (HeckeWeil.Money.payRight _ _ _ q410 _ q427)
     have q430 := HeckeWeil.Money.payRight _ _ _ q237 _ (@HeckeWeil.Money.payLeft 50000 _ q197 q204 q58 (@HeckeWeil.Money.payRight 50000 q426 q59 q196 q58 (@HeckeWeil.Money.payLeaf 0 50000 q58)))
     have q431 := HeckeWeil.Money.payRight _ _ _ q428 _ (HeckeWeil.Money.payRight _ _ _ q410 _ q430)
     have q432 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q404 _ q429) (HeckeWeil.Money.payLeft _ _ _ q404 _ q431)
     let q433 := q49 + (q236 + q52)
     have q434 := HeckeWeil.Money.payRight _ _ _ q433 _ (@HeckeWeil.Money.payLeft 50000 _ _ q204 q56 (@HeckeWeil.Money.payLeft 50000 q196 q57 q426 q56 (HeckeWeil.Money.payLeaf 0 50000 q56)))
     have q435 := HeckeWeil.Money.payRight _ _ _ q428 _ (HeckeWeil.Money.payRight _ _ _ q410 _ q434)
     have q436 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q47) (HeckeWeil.Money.DB.evenPos _ 40 q415)
     have q437 := (by ring : (ε * R / 10 ^ 6 = ε * R * (10 ^ 6)⁻¹ :))
     have q438 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
     have q439 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
     have q440 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
     have q441 := HeckeWeil.Money.NormLemma.tr _ _ _ q438 (HeckeWeil.Money.NormLemma.tr _ _ _ q439 q440)
     have q442 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q441
     have q443 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q442) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
     have q444 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.ticomm ε R) q443
     have q445 := HeckeWeil.Money.NormLemma.ticomm (R * ε) (HeckeWeil.Money.NormLemma.qp 0 999999)
     have q446 := HeckeWeil.Money.NormLemma.tr _ _ _ q437 (HeckeWeil.Money.NormLemma.tr _ _ _ q444 q445)
     have q447 := HeckeWeil.Money.Translate.r_eq _ (buffer ε R) _ _ (HeckeWeil.Money.NormLemma.rr F.b) q446
     have q448 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q447 hb)
     have q449 := HeckeWeil.Money.DB.mulPP _ _ q436 (HeckeWeil.Money.stepTL _ _ _ q388 q448)
     have q450 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q449)
     have q451 := HeckeWeil.Money.payLe _ _ _ _ _ _ q432 (HeckeWeil.Money.payLeft _ _ _ q404 _ q435) q450
     have q452 := HeckeWeil.Money.payLeft _ _ _ q29 _ (HeckeWeil.Money.payLeaf 85000 35000 q26)
     have q453 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58385000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 120000 (Real.log 1)) _ q452
     have q454 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payRight _ _ _ q170 _ q453)
     let q455 := HeckeWeil.Money.scale 0 q34
     let q456 := q455 + q409
     let q457 := q57 + q426
     let q458 := q433 + (q457 + q204)
     let q459 := q456 + q349 + q458
     have q460 := HeckeWeil.Money.payLeft _ _ _ q404 _ (HeckeWeil.Money.payLeft _ _ _ q459 _ q454)
     have q461 := HeckeWeil.Money.payLeft _ _ _ q458 _ (@HeckeWeil.Money.payLeft 35000 q456 _ q349 q34 (@HeckeWeil.Money.payLeft 35000 q455 q35 q409 q34 (@HeckeWeil.Money.payLeaf 0 35000 q34)))
     have q462 := HeckeWeil.Money.payLeft _ _ _ q404 _ (HeckeWeil.Money.payRight _ _ _ q428 _ q461)
     have q463 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 85000 q26) _ (HeckeWeil.Money.payLeaf 35000 35000 q28)
     have q464 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58385000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 120000 (Real.log 1)) _ q463
     have q465 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payRight _ _ _ q170 _ q464)
     have q466 := HeckeWeil.Money.payLeft _ _ _ q404 _ (HeckeWeil.Money.payLeft _ _ _ q459 _ q465)
     have q471 := fun (q467 : 0 < q122) => have q470 := (fun (q468 : q5 ≤ 0) => have q469 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q5) q468 :); (HeckeWeil.Money.absurdLe _ _ q469 q467 :) :);
       (HeckeWeil.Money.refuteLe _ _ q470 :)
     have q472 := HeckeWeil.Money.Translate.n_lt _ _ _ _ HeckeWeil.Money.Translate.nzero (HeckeWeil.Money.NormLemma.rr (Nat.cast j))
     have q473 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast k))
     have q474 := HeckeWeil.Money.DB.addPN _ _ (HeckeWeil.Money.Translate.yes _ _ q472 hj) q473
     have q475 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.protectCut _ q471 q422) q474
     have q476 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q475)
     have q477 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q460 q462) q466 q476
     have q478 := HeckeWeil.Money.stepLL _ _ _ q424 (HeckeWeil.Money.stepLL _ _ _ q451 q477)
     have q479 := HeckeWeil.Money.payRight _ _ _ q456 _ (@HeckeWeil.Money.payRight 25000 _ q45 q348 q41 (@HeckeWeil.Money.payLeft 25000 _ _ q44 q41 (@HeckeWeil.Money.payLeaf 10000 25000 q41)))
     let q480 := HeckeWeil.Money.scale 70000 q28
     let q481 := q154 + (q170 + (HeckeWeil.Money.scale 58385000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 120000 (Real.log 1) + (q27 + q480)))
     have q482 := HeckeWeil.Money.payRight _ _ _ q481 _ (HeckeWeil.Money.payLeft _ _ _ q458 _ q479)
     have q483 := HeckeWeil.Money.payLeft _ _ _ q480 _ (HeckeWeil.Money.payLeaf 60000 25000 q26)
     have q484 := HeckeWeil.Money.payRight 25000 (q27 + q480) (HeckeWeil.Money.scale 85000 q26 + q480) (HeckeWeil.Money.scale 58385000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 120000 (Real.log 1)) q26 q483
     have q485 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payRight _ _ _ q170 _ q484)
     have q486 := HeckeWeil.Money.payLeft _ _ _ q404 _ (HeckeWeil.Money.payLeft _ _ _ q459 _ q485)
     have q487 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q404 _ q482) q486
     have q488 := HeckeWeil.Money.payRight _ _ _ q278 _ (@HeckeWeil.Money.payLeft 25000 q98 _ q209 q96 (@HeckeWeil.Money.payRight 25000 q97 _ q94 q96 (@HeckeWeil.Money.payLeaf 25000 25000 q96)))
     have q489 := HeckeWeil.Money.payLeft _ _ _ q403 _ (HeckeWeil.Money.payRight _ _ _ q369 _ q488)
     have q490 := HeckeWeil.Money.payRight _ _ _ (q481 + (q456 + (q348 + (HeckeWeil.Money.scale 10000 q41 + q44)) + q458)) _ q489
     have q495 := fun (q491 : 0 ≤ q122) => have q494 := (fun (q492 : q5 < 0) => have q493 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.scaleSame 99 0 q5) q492 :); (HeckeWeil.Money.absurdLt _ _ q493 q491 :) :);
       (HeckeWeil.Money.refuteLt _ _ q494 :)
     have q496 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN (Focus.s F) 500) (HeckeWeil.Money.Translate.yes _ _ q421 hs)
     have q497 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast j))
     have q498 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.protectCut _ q495 q496) (HeckeWeil.Money.DB.addNN _ _ q497 q473)
     have q499 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 q7) q498
     have q500 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.addPN _ _ ht q499) (HeckeWeil.Money.protectCut _ q471 q422)
     have q501 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q500)
     let q502 := HeckeWeil.Money.scale 0 q41
     let q503 := q502 + q44
     have q504 := HeckeWeil.Money.payLeft _ _ _ q503 _ (HeckeWeil.Money.payRight _ _ _ q40 _ q339)
     have q505 := HeckeWeil.Money.payLeft _ _ _ q458 _ (HeckeWeil.Money.payRight _ _ _ q456 _ q504)
     let q506 := q369 + (q278 + (q94 + HeckeWeil.Money.scale 50000 q96 + q209)) + q403
     have q507 := HeckeWeil.Money.payLeft _ _ _ q506 _ (HeckeWeil.Money.payRight _ _ _ q481 _ q505)
     have q508 := HeckeWeil.Money.payRight _ _ _ q456 _ (@HeckeWeil.Money.payRight 10000 q503 _ q348 q41 (@HeckeWeil.Money.payLeft 10000 q502 _ q44 q41 (@HeckeWeil.Money.payLeaf 0 10000 q41)))
     have q509 := HeckeWeil.Money.payRight _ _ _ q481 _ (HeckeWeil.Money.payLeft _ _ _ q458 _ q508)
     have q510 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q507 (HeckeWeil.Money.payLeft _ _ _ q506 _ q509)
     have q511 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 10000 10000 q39)
     have q512 := HeckeWeil.Money.payRight _ _ _ q456 _ (HeckeWeil.Money.payLeft _ _ _ q503 _ q511)
     have q513 := HeckeWeil.Money.payRight _ _ _ q481 _ (HeckeWeil.Money.payLeft _ _ _ q458 _ q512)
     have q514 := HeckeWeil.Money.DB.scaleSame 999999999999999999999999999999 0 q12
     have q515 := HeckeWeil.Money.DB.Same.pos q514 (HeckeWeil.Money.DB.addPN _ _ ht q499)
     have q516 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q515)
     have q517 := HeckeWeil.Money.payLe _ _ _ _ _ _ q510 (HeckeWeil.Money.payLeft _ _ _ q506 _ q513) q516
     have q518 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q487 q490 q501) q517
     have q519 := HeckeWeil.Money.payLeaf 85000 35000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have q520 := HeckeWeil.Money.payRight _ _ _ q455 _ (HeckeWeil.Money.payRight _ _ _ q37 _ q519)
     let q521 := HeckeWeil.Money.scale 20000 q39 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0))
     let q522 := q521 + q503
     have q523 := HeckeWeil.Money.payLeft _ _ _ q458 _ (HeckeWeil.Money.payLeft _ _ _ q522 _ q520)
     have q524 := HeckeWeil.Money.payLeft _ _ _ q506 _ (HeckeWeil.Money.payRight _ _ _ q352 _ q523)
     have q525 := HeckeWeil.Money.payRight _ _ _ q27 _ (HeckeWeil.Money.payLeaf 35000 35000 q28)
     have q526 := HeckeWeil.Money.payRight 35000 q30 (q27 + q480) (HeckeWeil.Money.scale 58385000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 120000 (Real.log 1)) q28 q525
     have q527 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payRight _ _ _ q170 _ q526)
     have q528 := HeckeWeil.Money.payLeft _ _ _ (q456 + q522 + q458) _ q527
     have q529 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q524 (HeckeWeil.Money.payLeft _ _ _ q506 _ q528)
     have q530 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 85000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 35000 35000 q36)
     have q531 := HeckeWeil.Money.payLeft _ _ _ q522 _ (HeckeWeil.Money.payRight _ _ _ q455 _ q530)
     have q532 := HeckeWeil.Money.payRight _ _ _ q352 _ (HeckeWeil.Money.payLeft _ _ _ q458 _ q531)
     have q533 := HeckeWeil.Money.payLe _ _ _ _ _ _ q529 (HeckeWeil.Money.payLeft _ _ _ q506 _ q532) (@HeckeWeil.Money.flipEq q36 _ (@HeckeWeil.Money.DB.mulLogP _ q7 (@HeckeWeil.Money.DB.Same.pos q7 q10
       (HeckeWeil.Money.DB.scaleSame 99 0 q7) q475)))
     have q534 := HeckeWeil.Money.payLeaf 60000 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let q535 := HeckeWeil.Money.scale 70000 q36
     have q536 := HeckeWeil.Money.payRight _ _ _ q455 _ (HeckeWeil.Money.payRight _ _ _ q535 _ q534)
     have q537 := HeckeWeil.Money.payLeft _ _ _ q458 _ (HeckeWeil.Money.payLeft _ _ _ q522 _ q536)
     have q538 := HeckeWeil.Money.payLeft _ _ _ q404 _ (HeckeWeil.Money.payRight _ _ _ q352 _ q537)
     have q539 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q538 (@HeckeWeil.Money.payRight 25000 q404 q506 _ q96 q489)
     have q540 := HeckeWeil.Money.payRight _ _ _ q278 _ (@HeckeWeil.Money.payRight 25000 q209 _ q98 q99 (@HeckeWeil.Money.payLeft 25000 q100 _ q208 q99 (@HeckeWeil.Money.payLeaf 25000 25000 q99)))
     have q541 := HeckeWeil.Money.payLeft _ _ _ q403 _ (HeckeWeil.Money.payRight _ _ _ q369 _ q540)
     let q542 := q535 + HeckeWeil.Money.scale 60000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let q543 := q455 + q542
     let q544 := q543 + q522
     let q545 := q544 + q458
     let q546 := q352 + q545
     have q547 := HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.DB.Same.pos q95 _ (@HeckeWeil.Money.DB.scaleSame 99 0 q95) q500)
     have q548 := HeckeWeil.Money.payLe _ _ _ _ _ _ q539 (HeckeWeil.Money.payRight _ _ _ q546 _ q541) (HeckeWeil.Money.flipEq _ _ q547)
     have q549 := HeckeWeil.Money.stepLL _ _ _ q518 (HeckeWeil.Money.stepLL _ _ _ q533 q548)
     have q550 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q344 q391) (HeckeWeil.Money.stepLL _ _ _ q478 q549)
     have q551 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q190 q294) q550
     let q552 := HeckeWeil.Money.scale 50000 q99
     let q553 := q552 + q208
     have q554 := HeckeWeil.Money.payLeft _ _ _ q553 _ (@HeckeWeil.Money.payLeft 25000 _ q94 q97 q93 (@HeckeWeil.Money.payLeaf 0 25000 q93))
     have q555 := HeckeWeil.Money.payRight _ _ _ q369 _ (HeckeWeil.Money.payRight _ _ _ q278 _ q554)
     have q556 := HeckeWeil.Money.payRight _ _ _ q546 _ (HeckeWeil.Money.payLeft _ _ _ q403 _ q555)
     have q557 := HeckeWeil.Money.payLeaf 58385000 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q558 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120000 (Real.log 1)) _ q557
     have q559 := HeckeWeil.Money.payRight _ _ _ q170 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q558)
     have q560 := HeckeWeil.Money.payLeft _ _ _ q545 _ (HeckeWeil.Money.payRight _ _ _ q154 _ q559)
     let q561 := HeckeWeil.Money.scale 0 q93
     let q562 := q561 + q97
     let q563 := q562 + q553
     have q564 := HeckeWeil.Money.payLeft _ _ _ (q369 + (q278 + q563) + q403) _ q560
     have q565 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7))) _ (@HeckeWeil.Money.payLeft 25000 q87 _ q89 q86 (@HeckeWeil.Money.payLeaf 25000 25000 q86))
     have q566 := HeckeWeil.Money.payRight _ _ _ q369 _ (HeckeWeil.Money.payLeft _ _ _ q563 _ q565)
     let q567 := HeckeWeil.Money.scale 58410000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 120000 (Real.log 1) + q30
     let q568 := q154 + (q170 + q567)
     let q569 := q568 + q545
     have q570 := HeckeWeil.Money.payRight _ _ _ q569 _ (HeckeWeil.Money.payLeft _ _ _ q403 _ q566)
     have q571 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN (Nat.cast d) 1) (@HeckeWeil.Money.DB.mulNN _ _ (@HeckeWeil.Money.DB.evenNN q55 1) (@HeckeWeil.Money.DB.mulNN ε _ (@HeckeWeil.Money.relax _ ε he)
       (@HeckeWeil.Money.DB.mulNN _ _ q473 q497)))
     have q572 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 0 7 q78) q571
     have q573 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q574 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 29)
     have q575 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 29
     have q576 := HeckeWeil.Money.NormLemma.qp_pow 9 0 30 999999999999999999999999999999 0 rfl
     have q577 := HeckeWeil.Money.NormLemma.tr _ _ _ q574 (HeckeWeil.Money.NormLemma.tr _ _ _ q575 q576)
     have q578 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 30) q577
     have q579 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q578
     have q580 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0)
     have q581 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 30) (HeckeWeil.Money.NormLemma.tr _ _ _ q579 q580)
     have q582 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr τ) (@HeckeWeil.Money.NormLemma.tr _ _ q10 (@HeckeWeil.Money.NormLemma.co₂ _ q6 q6 _ q122 (@HeckeWeil.Money.NormLemma.rr q6)
       (HeckeWeil.Money.NormLemma.tr _ _ _ q419 q420)) (@HeckeWeil.Money.NormLemma.tr _ _ q10 (@HeckeWeil.Money.NormLemma.ticomm q6 q122) (@HeckeWeil.Money.NormLemma.tiass _ q5 q6)))
     have q583 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q581 q582
     have q584 := HeckeWeil.Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q583)
     let q585 := τ + q6 * Param.L u
     have q586 := HeckeWeil.Money.Translate.zceil (OfScientific.ofScientific 1 false 30 * q585)
     have q587 := HeckeWeil.Money.NormLemma.tr _ (-Int.cast ⌊-(OfScientific.ofScientific 1 false 30 * (τ + q6 * (q5 * 100)))⌋) _ q586 (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q584)
     have q588 := HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q587 (HeckeWeil.Money.NormLemma.rr 0)
     have q589 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.nceil _) q588
     have q590 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q589 (HeckeWeil.Money.NormLemma.qp_nat 1)
     have q591 := HeckeWeil.Money.NormLemma.ticomm q22 (HeckeWeil.Money.NormLemma.qp 1 0)
     have q592 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q590 q591) (HeckeWeil.Money.NormLemma.rr (Nat.cast k))
     have q593 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 1 0) q22 (Nat.cast k)
     have q594 := HeckeWeil.Money.Translate.rdiv (ε * Focus.r F ^ 2 :) 8
     have q595 := HeckeWeil.Money.Translate.rdiv F.b (Focus.s F ^ 40 :)
     have q596 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Focus.s F)) (HeckeWeil.Money.NormLemma.qp_nat 39)
     have q597 := HeckeWeil.Money.NormLemma.tr _ _ _ q596 (HeckeWeil.Money.NormLemma.rpnat (Focus.s F) 39)
     have q598 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Focus.s F) 40) q597
     have q599 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr F.b) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q598)
     have q600 := HeckeWeil.Money.NormLemma.tr _ _ _ q599 (HeckeWeil.Money.NormLemma.ticomm F.b (q47⁻¹))
     have q601 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q595 q600) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have q602 := HeckeWeil.Money.NormLemma.tr _ _ _ q601 (HeckeWeil.Money.NormLemma.rpnat q55 1)
     have q603 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (F.b / Focus.s F ^ OfNat.ofNat (nat_lit 40)) (Nat.cast (OfNat.ofNat (nat_lit 2))) :) _ (HeckeWeil.Money.Translate.rpowN (Focus.r F) 2) q602
     have q604 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr ε) q603
     have q605 := HeckeWeil.Money.NormLemma.tr _ _ _ q604 (@HeckeWeil.Money.NormLemma.ticomm ε _)
     have q606 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 7)
     have q607 := HeckeWeil.Money.NormLemma.tr _ _ _ q606 (HeckeWeil.Money.NormLemma.qp_inv 7 0)
     have q608 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q605 q607
     have q609 := HeckeWeil.Money.NormLemma.tr _ _ _ q608 (@HeckeWeil.Money.NormLemma.ticomm _ _)
     have q610 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast d)) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have q611 := HeckeWeil.Money.NormLemma.tr _ _ _ q610 (HeckeWeil.Money.NormLemma.rpnat (Nat.cast d) 1)
     have q612 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast d) 2) q611
     have q613 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast j)) q612
     have q614 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast j) q42
     have q615 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q613 q614) (HeckeWeil.Money.NormLemma.rr (Nat.cast k))
     have q616 := HeckeWeil.Money.NormLemma.tr _ _ _ q615 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass q42 _ _) (@HeckeWeil.Money.NormLemma.co₂ _ q42 q42 _ _ (@HeckeWeil.Money.NormLemma.rr q42)
       (@HeckeWeil.Money.NormLemma.ticomm _ _)))
     have q617 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q594 q609) q616
     have q618 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 0 7)
     have q619 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass q42 _ _) (@HeckeWeil.Money.NormLemma.co₂ _ q42 q42 _ q74 (@HeckeWeil.Money.NormLemma.rr q42) (@HeckeWeil.Money.NormLemma.tr _ _ q74
       (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass _ ε _)))
     have q620 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) q619
     have q621 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q618 q620
     have q622 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) q621
     have q623 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q592 q593) (HeckeWeil.Money.NormLemma.tr _ _ _ q617 q622)
     have q627 := HeckeWeil.Money.payRight _ _ _ q377 _ (@HeckeWeil.Money.payLeft 25000 _ q115 q395 q114 (@HeckeWeil.Money.payRight 25000 _ _ q112 q114 (@HeckeWeil.Money.payLeaf 0 25000 q114)))
     let q628 := HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7)) + (HeckeWeil.Money.scale 50000 q86 + q89)
     have q629 := HeckeWeil.Money.payRight _ _ _ (q369 + (q628 + q563)) _ (HeckeWeil.Money.payLeft _ _ _ q402 _ q627)
     have q630 := HeckeWeil.Money.payRight _ _ _ q628 _ (@HeckeWeil.Money.payRight 25000 q553 _ q562 q101 (@HeckeWeil.Money.payRight 25000 q208 _ q552 q101 (@HeckeWeil.Money.payLeaf 0 25000 q101)))
     let q631 := HeckeWeil.Money.scale 0 q114
     let q632 := q112 + q631
     let q633 := q632 + q395
     have q634 := HeckeWeil.Money.payLeft _ _ _ (q377 + q633 + q402) _ (HeckeWeil.Money.payRight _ _ _ q369 _ q630)
     have q635 := HeckeWeil.Money.payRight _ _ _ q377 _ (@HeckeWeil.Money.payLeft 25000 q632 _ q395 q111 (@HeckeWeil.Money.payLeft 25000 q112 _ q631 q111 (@HeckeWeil.Money.payLeaf 25000 25000 q111)))
     let q636 := q562 + (q552 + HeckeWeil.Money.scale 25000 q101)
     have q637 := HeckeWeil.Money.payRight _ _ _ (q369 + (q628 + q636)) _ (HeckeWeil.Money.payLeft _ _ _ q402 _ q635)
     have q638 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q569 _ q634) (HeckeWeil.Money.payRight _ _ _ q569 _ q637)
     have q639 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ q122 _ q12 (HeckeWeil.Money.NormLemma.tr _ _ _ q419 q420) q582) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q5 q12)
       (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q95 (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q5 q12)))
     have q640 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr ε) (HeckeWeil.Money.NormLemma.qp_nat 2)
     have q641 := HeckeWeil.Money.NormLemma.tr _ _ _ q640 (HeckeWeil.Money.NormLemma.rpnat ε 2)
     have q642 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN ε 3) q641
     have q643 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr R) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have q644 := HeckeWeil.Money.NormLemma.tr _ _ _ q643 (HeckeWeil.Money.NormLemma.rpnat R 1)
     have q645 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN R 2) q644
     have q646 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q642 q645
     have q647 := HeckeWeil.Money.NormLemma.ticomm (ε ^ 3 :) (R ^ 2 :)
     have q648 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q646 q647) (HeckeWeil.Money.NormLemma.rr (Nat.cast j))
     have q649 := HeckeWeil.Money.NormLemma.tiass (R ^ 2 :) (ε ^ 3 :) (Nat.cast j)
     have q650 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q648 q649) q612
     have q651 := HeckeWeil.Money.NormLemma.tiass (R ^ 2 :) (ε ^ 3 * Nat.cast j :) q42
     have q652 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (R ^ 2 :)) (@HeckeWeil.Money.NormLemma.tr _ _ q110 (@HeckeWeil.Money.NormLemma.tiass _ _ q42) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q105
       (@HeckeWeil.Money.NormLemma.rr _) q614))
     have q653 := HeckeWeil.Money.NormLemma.tr _ _ _ q650 (HeckeWeil.Money.NormLemma.tr _ _ _ q651 q652)
     have q654 := HeckeWeil.Money.Translate.r_le (Param.L u * q585) _ _ _ q639 q653
     have q655 := HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.DB.Same.pos q95 _ (@HeckeWeil.Money.DB.scaleSame 99 0 q95) q500) (HeckeWeil.Money.Translate.yes _ _ q654 mesh)
     have q656 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q655)
     have q657 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q569 _ q629) q638 q656
     let q658 := q377 + (HeckeWeil.Money.scale 50000 q111 + q631 + q395) + q402
     have q659 := HeckeWeil.Money.payLeft _ _ _ q658 _ (@HeckeWeil.Money.payRight 25000 _ _ q369 q86 (@HeckeWeil.Money.payLeft 25000 q278 q628 q636 q86 q565))
     have q660 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7))) _ (@HeckeWeil.Money.payRight 25000 q89 _ q87 q88 (@HeckeWeil.Money.payLeaf 35000 25000 q88))
     have q661 := HeckeWeil.Money.payRight _ _ _ q369 _ (HeckeWeil.Money.payLeft _ _ _ q636 _ q660)
     have q662 := HeckeWeil.Money.payRight _ _ _ q569 _ (HeckeWeil.Money.payLeft _ _ _ q658 _ q661)
     let q663 := q87 + HeckeWeil.Money.scale 60000 q88
     let q664 := HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7)) + q663 + q636
     have q665 := HeckeWeil.Money.payLeft _ _ _ q664 _ (@HeckeWeil.Money.payLeft 25000 q73 _ q368 q67 (@HeckeWeil.Money.payLeft 25000 q68 _ q72 q67 (@HeckeWeil.Money.payLeaf 25000 25000 q67)))
     have q666 := HeckeWeil.Money.payRight _ _ _ q569 _ (HeckeWeil.Money.payLeft _ _ _ q658 _ q665)
     have q671 := fun (q667 : 0 < q92) => have q670 := (fun (q668 : q85 ≤ 0) => have q669 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q85) q668 :); (HeckeWeil.Money.absurdLe _ _ q669 q667 :) :);
       (HeckeWeil.Money.refuteLe _ _ q670 :)
     let q676 := HeckeWeil.Money.scale 50000 q67 + q72 + q368 + q664
     have q677 := HeckeWeil.Money.payRight _ _ _ q676 _ (@HeckeWeil.Money.payLeft 25000 _ _ q402 q104 (@HeckeWeil.Money.payLeft 25000 q377 q109 q633 q104 (@HeckeWeil.Money.payRight 25000 q222 q108 _ q104 q217)))
     have q678 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25000 q104) _ (HeckeWeil.Money.payLeaf 25000 25000 q106)
     have q679 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 50000 (Real.log R)) _ q678
     have q680 := HeckeWeil.Money.payLeft _ _ _ q402 _ (HeckeWeil.Money.payLeft _ _ _ q633 _ q679)
     have q681 := HeckeWeil.Money.payRight _ _ _ q569 _ (HeckeWeil.Money.payRight _ _ _ q676 _ q680)
     have q682 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q569 _ q677) q681
     have q688 := fun (q683 : 0 < q113) (q684 : (0 ≤ R ^ 2 :)) => have q687 := (fun (q685 : q110 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q684 q685) q683 :); (HeckeWeil.Money.refuteLe _ _ q687 :)
     have q689 := HeckeWeil.Money.protectCut _ q688 q655 (HeckeWeil.Money.DB.evenNN R 1)
     have q690 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q689)
     have q691 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 25000 _ _ q569 q111 (@HeckeWeil.Money.payRight 25000 _ q658 _ q111 (HeckeWeil.Money.payLeft _ _ _ q402 _ q635))) q682 q690
     have q692 := HeckeWeil.Money.payRight _ _ _ q543 _ (@HeckeWeil.Money.payRight 25000 q503 _ q521 q43 (@HeckeWeil.Money.payRight 25000 q44 _ q502 q43 (@HeckeWeil.Money.payLeaf 25000 25000 q43)))
     have q693 := HeckeWeil.Money.payRight _ _ _ q568 _ (HeckeWeil.Money.payLeft _ _ _ q458 _ q692)
     let q694 := q109 + q633
     let q695 := q694 + q402
     have q696 := HeckeWeil.Money.payLeft _ _ _ (q676 + q695) _ q693
     have q697 := HeckeWeil.Money.payLeft _ _ _ q71 _ (HeckeWeil.Money.payLeaf 60000 25000 q69)
     have q698 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 50000 q67) _ q697
     have q699 := HeckeWeil.Money.payLeft _ _ _ q664 _ (HeckeWeil.Money.payLeft _ _ _ q368 _ q698)
     let q700 := q543 + (q521 + (q502 + HeckeWeil.Money.scale 50000 q43))
     let q701 := q568 + (q700 + q458)
     have q702 := HeckeWeil.Money.payRight _ _ _ q701 _ (HeckeWeil.Money.payLeft _ _ _ q695 _ q699)
     have q708 := fun (q703 : 0 < q110) (q704 : (0 ≤ ε ^ 3 :)) => have q707 := (fun (q705 : q105 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q704 q705) q703 :); (HeckeWeil.Money.refuteLe _ _ q707 :)
     have q709 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame ε 1) (HeckeWeil.Money.relax _ _ he)
     have q710 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q708 q689 q709)
     have q711 := HeckeWeil.Money.payLe _ _ _ _ _ _ q681 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q696 q702) (HeckeWeil.Money.weakenEq _ _ q710)
     have q712 := HeckeWeil.Money.payRight _ _ _ q433 _ (@HeckeWeil.Money.payRight 25000 q204 _ q457 q61 (@HeckeWeil.Money.payRight 25000 q62 _ _ q61 (@HeckeWeil.Money.payLeaf 25000 25000 q61)))
     have q713 := HeckeWeil.Money.payRight _ _ _ q568 _ (HeckeWeil.Money.payRight _ _ _ q700 _ q712)
     have q714 := HeckeWeil.Money.payLeft _ _ _ (q369 + q664 + q695) _ q713
     have q720 := fun (q715 : 0 < q85) (q716 : 0 ≤ q22) => have q719 := (fun (q717 : @LE.le ℝ _ (Nat.cast k) 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q716 q717) q715 :); (HeckeWeil.Money.refuteLe _ _ q719 :)
     have q726 := HeckeWeil.Money.payRight _ _ _ q73 _ (@HeckeWeil.Money.payLeft 25000 q77 _ q82 _ (@HeckeWeil.Money.payLeft 25000 _ _ q76 _ (@HeckeWeil.Money.payLeaf 75000 25000 _)))
     have q727 := HeckeWeil.Money.payLeft _ _ _ q695 _ (HeckeWeil.Money.payLeft _ _ _ q664 _ q726)
     have q728 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q701 _ q727) q714
     have q729 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 60000 q69) _ (HeckeWeil.Money.payLeaf 25000 25000 q70)
     have q730 := HeckeWeil.Money.payLeft _ _ _ q83 _ (HeckeWeil.Money.payRight _ _ _ q68 _ q729)
     have q731 := HeckeWeil.Money.payLeft _ _ _ q695 _ (HeckeWeil.Money.payLeft _ _ _ q664 _ q730)
     have q733 := HeckeWeil.Money.payLeft _ _ _ q62 _ (HeckeWeil.Money.payLeaf 25000 25000 q60)
     have q734 := HeckeWeil.Money.payRight _ _ _ q433 _ (HeckeWeil.Money.payRight _ _ _ q457 _ q733)
     have q735 := HeckeWeil.Money.payRight _ _ _ q568 _ (HeckeWeil.Money.payRight _ _ _ q700 _ q734)
     have q736 := HeckeWeil.Money.payLeft _ _ _ (q84 + q664 + q695) _ q735
     have q737 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q736 (HeckeWeil.Money.payRight _ _ _ q701 _ q731)
     have q738 := HeckeWeil.Money.payRight _ _ _ q73 _ (@HeckeWeil.Money.payLeft 25000 q77 _ q82 q75 (@HeckeWeil.Money.payRight 25000 q76 _ _ q75 (@HeckeWeil.Money.payLeaf 25000 25000 q75)))
     have q739 := HeckeWeil.Money.payLeft _ _ _ q695 _ (HeckeWeil.Money.payLeft _ _ _ q664 _ q738)
     let q740 := q457 + q63
     let q741 := q433 + q740
     have q742 := HeckeWeil.Money.payRight _ _ _ (q568 + (q700 + q741)) _ q739
     have q744 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 25000 _ _ _ q43 (@HeckeWeil.Money.payRight 25000 _ _ q568 q43 (@HeckeWeil.Money.payLeft 25000 q544 q700 q741 q43 q692))) q742
     have q745 := HeckeWeil.Money.payRight _ _ _ q73 _ (@HeckeWeil.Money.payRight 25000 q82 _ q77 q79 (@HeckeWeil.Money.payLeft 25000 q80 _ _ q79 (@HeckeWeil.Money.payLeaf 25000 25000 q79)))
     have q746 := HeckeWeil.Money.payLeft _ _ _ q695 _ (HeckeWeil.Money.payLeft _ _ _ q664 _ q745)
     let q747 := q544 + q741
     let q748 := q568 + q747
     have q754 := fun (q749 : 0 < q105) (q750 : @LE.le ℝ _ 0 (Nat.cast j)) => have q753 := (fun (q751 : q42 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q751 q750) q749 :); (HeckeWeil.Money.refuteLe _ _ q753 :)
     have q755 := HeckeWeil.Money.protectCut _ q754 (HeckeWeil.Money.protectCut _ q708 q689 q709) q497
     have q760 := HeckeWeil.Money.payLeaf 25000 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7))
     have q761 := HeckeWeil.Money.payLeft _ _ _ q636 _ (HeckeWeil.Money.payLeft _ _ _ q663 _ q760)
     have q762 := HeckeWeil.Money.payLeft _ _ _ q695 _ (HeckeWeil.Money.payRight _ _ _ q84 _ q761)
     have q763 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q748 _ q762) (HeckeWeil.Money.payRight _ _ _ q748 _ q746)
     have q764 := HeckeWeil.Money.payRight _ _ _ q73 _ (@HeckeWeil.Money.payRight 25000 q82 _ q77 q81 (@HeckeWeil.Money.payRight 25000 _ _ q80 q81 (@HeckeWeil.Money.payLeaf 25000 25000 q81)))
     let q765 := HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7)) + q663
     let q766 := q765 + q636
     have q767 := HeckeWeil.Money.payLeft _ _ _ q695 _ (HeckeWeil.Money.payLeft _ _ _ q766 _ q764)
     have q769 := HeckeWeil.Money.payRight _ _ _ q161 _ (HeckeWeil.Money.payLeaf 0 40137421 q22)
     have q770 := HeckeWeil.Money.payLeft _ _ _ q567 _ (HeckeWeil.Money.payRight _ _ _ q169 _ q769)
     have q771 := HeckeWeil.Money.payLeft _ _ _ q747 _ (HeckeWeil.Money.payRight _ _ _ q154 _ q770)
     let q772 := q73 + (q77 + (q80 + HeckeWeil.Money.scale 50000 q81))
     let q773 := q772 + q766
     let q774 := q773 + q695
     let q775 := HeckeWeil.Money.scale 0 q22
     have q776 := HeckeWeil.Money.payLeft _ _ _ q775 _ (HeckeWeil.Money.payLeaf 0 40137421 q20)
     have q777 := HeckeWeil.Money.payLeft _ _ _ q567 _ (HeckeWeil.Money.payRight _ _ _ q169 _ q776)
     have q778 := HeckeWeil.Money.payLeft _ _ _ q747 _ (HeckeWeil.Money.payRight _ _ _ q154 _ q777)
     let q782 := HeckeWeil.Money.scale 1 q14
     let q783 := HeckeWeil.Money.scale 1000000000000000000000000000000 q12
     have q790 := HeckeWeil.Money.payLeaf 0 100000000000000000000000000000000 q7
     let q791 := HeckeWeil.Money.scale 1000000000000000000000000000000 τ
     let q792 := HeckeWeil.Money.scale 1000000000000000000000000000000 q10 + q783
     have q793 := HeckeWeil.Money.payLeft _ _ _ q792 _ (HeckeWeil.Money.payRight _ _ _ q791 _ q790)
     let q794 := HeckeWeil.Money.scale 1 q17
     let q795 := q782 + q794
     let q796 := HeckeWeil.Money.scale 1 q18
     let q797 := HeckeWeil.Money.scale 1 q20
     let q798 := q796 + q797
     let q799 := q795 + q798
     let q800 := q791 + q129
     let q801 := q800 + q792 + q799
     let q802 := q791 + HeckeWeil.Money.scale 100000000000000000000000000000000 q7 + q792
     have q803 := HeckeWeil.Money.payScale 1000000000000000000000000000000 100 q801 (q802 + q799) q7 (HeckeWeil.Money.payLeft _ _ _ q799 _ q793)
     have q804 := HeckeWeil.Money.payLeft _ _ _ q799 _ (@HeckeWeil.Money.payRight 1000000000000000000000000000000 q792 _ q800 q10 (@HeckeWeil.Money.payLeft 1000000000000000000000000000000 _ _ q783 q10
       (@HeckeWeil.Money.payLeaf 1000000000000000000000000000000 1000000000000000000000000000000 q10)))
     have q805 := HeckeWeil.Money.payScale 1000000000000000000000000000000 1 q801 (q800 + (HeckeWeil.Money.scale 2000000000000000000000000000000 q10 + q783) + q799) q10 q804
     have q807 := HeckeWeil.Money.payLeaf 0 1000000000000000000000000000000 τ
     have q808 := HeckeWeil.Money.payLeft _ _ _ q792 _ (HeckeWeil.Money.payLeft _ _ _ q129 _ q807)
     have q809 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q799 _ q808) q804
     have q810 := HeckeWeil.Money.payLeft _ _ _ q799 _ (@HeckeWeil.Money.payRight 1000000000000000000000000000000 q792 _ q145 q12 (@HeckeWeil.Money.payRight 1000000000000000000000000000000 q783 _ _ q12
       (@HeckeWeil.Money.payLeaf 1000000000000000000000000000000 1000000000000000000000000000000 q12)))
     let q812 := q145 + q792
     have q813 := HeckeWeil.Money.payRight _ _ _ q812 _ (@HeckeWeil.Money.payLeft 1 q795 _ q798 q14 (@HeckeWeil.Money.payLeft 1 q782 _ q794 q14 (@HeckeWeil.Money.payLeaf 1 1 q14)))
     let q814 := HeckeWeil.Money.scale 2 q14
     have q815 := HeckeWeil.Money.payScale 1 1 (q812 + q799) (q812 + (q814 + q794 + q798)) q14 q813
     have q817 := HeckeWeil.Money.payRight _ _ _ q812 _ (@HeckeWeil.Money.payLeft 1 _ _ q798 q17 (@HeckeWeil.Money.payRight 1 _ q794 q814 q17 (@HeckeWeil.Money.payLeaf 0 1 q17)))
     let q818 := HeckeWeil.Money.scale 0 q17
     have q819 := HeckeWeil.Money.payLeft _ _ _ q818 _ (HeckeWeil.Money.payLeaf 1 1 q14)
     have q820 := HeckeWeil.Money.payRight _ _ _ q812 _ (HeckeWeil.Money.payLeft _ _ _ q798 _ q819)
     let q823 := q782 + q818
     have q824 := HeckeWeil.Money.payRight _ _ _ q823 _ (@HeckeWeil.Money.payLeft 1 q796 _ q797 q18 (@HeckeWeil.Money.payLeaf 1 1 q18))
     have q825 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q812 _ q824)
     let q826 := HeckeWeil.Money.scale 2 q18
     have q827 := HeckeWeil.Money.payRight _ _ _ q826 _ (HeckeWeil.Money.payLeaf 1 1 q20)
     have q828 := HeckeWeil.Money.payRight _ _ _ q812 _ (HeckeWeil.Money.payRight _ _ _ q823 _ q827)
     let q830 := HeckeWeil.Money.scale 2 q20
     have q831 := HeckeWeil.Money.payLeft _ _ _ q830 _ (HeckeWeil.Money.payLeaf 1 1 q18)
     have q832 := HeckeWeil.Money.payRight _ _ _ q812 _ (HeckeWeil.Money.payRight _ _ _ q823 _ q831)
     have q833 := HeckeWeil.Money.payRight _ _ _ q782 _ (HeckeWeil.Money.payLeaf 0 1 q17)
     have q834 := HeckeWeil.Money.payLeft _ _ _ (q796 + q830) _ q833
     have q842 := fun (q779 : HeckeWeil.Money.scale 1 q10 = HeckeWeil.Money.scale 100 q7) (q780 : q12 = q12) (q781 : q782 = q783) (q784 : q17 = q17) (q785 : q20 = q20) (q786 : q18 ≤ q17) (q787 : 0 < τ) (q788 : 0 < q7) =>
       have q806 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q803 q805 (@HeckeWeil.Money.flipEq _ _ q779) :); have q811 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q809 q810 (HeckeWeil.Money.flipEq _ _ q780) :);
       have q816 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 1000000000000000000000000000000 _ _ q12 q810) q815 (HeckeWeil.Money.flipEq _ _ q781) :); have q821 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q817
       (HeckeWeil.Money.payNeg _ _ _ _ q820) (HeckeWeil.Money.weakenEq _ _ q784) :); have q822 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q806 q811) (HeckeWeil.Money.stepLL _ _ _ q816 q821) :);
       have q829 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q825 q828 (HeckeWeil.Money.flipEq _ _ q785) :); have q835 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q832 (HeckeWeil.Money.payRight _ _ _ q812 _ q834) q786 :); have q841 := (fun
       (q789 : q20 < 0) => have q836 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 q799 _ q802 q20 (@HeckeWeil.Money.payRight 1 q798 _ q795 q20 (@HeckeWeil.Money.payRight 1 q797 q830 q796 q20
       (HeckeWeil.Money.payLeaf 1 1 q20)))) (@HeckeWeil.Money.payZero 1 _) q789 :); have q837 := (HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 99999999999999999999999999999999 _ _ _ _ q7
       (@HeckeWeil.Money.payZero 100000000000000000000000000000000 _) (@HeckeWeil.Money.payLeft 100000000000000000000000000000000 _ q802 _ q7 q793) q788) q836 :); have q838 := (HeckeWeil.Money.stepTT _ _ _
       (@HeckeWeil.Money.payLt 999999999999999999999999999999 _ _ _ _ τ (@HeckeWeil.Money.payZero 1000000000000000000000000000000 _) (@HeckeWeil.Money.payLeft 1000000000000000000000000000000 q812 _ _ τ q808) q787) q837 :);
       have q839 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q829 q835) q838 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q822 q839) :) :); (HeckeWeil.Money.refuteLt _ _ q841 :)
     have q843 := HeckeWeil.Money.DB.mulScale 999999999999999999999999999999 0 q12
     have q844 := HeckeWeil.Money.protectCut _ q842 (HeckeWeil.Money.DB.mulScale 99 0 q7) (HeckeWeil.Money.NormLemma.rr q12) q843 (HeckeWeil.Money.NormLemma.rr q17) (HeckeWeil.Money.NormLemma.rr q20) (HeckeWeil.Money.DB.floorA q17) ht q475
     have q845 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.maxL _ _ q844)
     have q846 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q774 _ q771) (HeckeWeil.Money.payLeft _ _ _ q774 _ q778) q845
     let q847 := q169 + (q21 + q775)
     let q848 := q847 + q567
     have q849 := HeckeWeil.Money.payLeft _ _ _ q848 _ (HeckeWeil.Money.payLeft _ _ _ q153 _ q142)
     have q850 := HeckeWeil.Money.payLeft _ _ _ q774 _ (HeckeWeil.Money.payLeft _ _ _ q747 _ q849)
     have q851 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 80274842000000000000000000000000000000 _) q850 ht
     have q852 := HeckeWeil.Money.payLeft _ _ _ q848 _ (@HeckeWeil.Money.payLeft 40137421 _ q131 q153 _ (@HeckeWeil.Money.payLeft 40137421 _ _ q130 _ (@HeckeWeil.Money.payLeaf 0 40137421 _)))
     have q853 := HeckeWeil.Money.payLeft _ _ _ q774 _ (HeckeWeil.Money.payLeft _ _ _ q747 _ q852)
     let q854 := HeckeWeil.Money.scale 0 1 + q130 + q153
     let q855 := q854 + q848 + q747 + q774
     have q856 := HeckeWeil.Money.payScale 5791 6931 q855 (q131 + q153 + q848 + q747 + q774) 1 q853
     have q857 := HeckeWeil.Money.payLeaf 58410000 57910000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q858 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120000 (Real.log 1)) _ q857
     have q859 := HeckeWeil.Money.payRight _ _ _ q847 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q858)
     have q860 := HeckeWeil.Money.payLeft _ _ _ q747 _ (HeckeWeil.Money.payRight _ _ _ q854 _ q859)
     have q861 := HeckeWeil.Money.payScale 5791 10000 q855 (q854 + (q847 + (HeckeWeil.Money.scale 116320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 120000 (Real.log 1) + q30)) + q747 + q774) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q774 _ q860)
     have q862 := HeckeWeil.Money.payLt _ _ _ _ _ _ q856 q861 HeckeWeil.Money.LogConst.lower
     have q866 := HeckeWeil.Money.payLeaf 58320000 58000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q867 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120000 (Real.log 1)) _ q866
     have q868 := HeckeWeil.Money.payRight _ _ _ q847 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q867)
     have q869 := HeckeWeil.Money.payLeft _ _ _ q747 _ (HeckeWeil.Money.payRight _ _ _ q854 _ q868)
     have q870 := HeckeWeil.Money.payLeft _ _ _ q740 _ (@HeckeWeil.Money.payRight 58000000 _ q53 q49 q50 (@HeckeWeil.Money.payLeft 58000000 q236 _ q52 q50 (@HeckeWeil.Money.payLeaf 2000000 58000000 q50)))
     let q871 := HeckeWeil.Money.scale 58320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 120000 (Real.log 1) + q30
     let q872 := q847 + q871
     let q873 := q854 + q872
     have q874 := HeckeWeil.Money.payRight _ _ _ q873 _ (HeckeWeil.Money.payRight _ _ _ q544 _ q870)
     have q875 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0) q414
     have q876 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q774 _ q869) (HeckeWeil.Money.payLeft _ _ _ q774 _ q874) q875
     have q877 := HeckeWeil.Money.payLeft _ _ _ q401 _ (HeckeWeil.Money.payLeaf 60000 60000 q121)
     have q878 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ q877
     have q879 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 50000
       (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0)))) _ q878
     have q880 := HeckeWeil.Money.payRight _ _ _ q773 _ (HeckeWeil.Money.payRight _ _ _ q694 _ q879)
     let q881 := q873 + (q544 + (q54 + q740))
     have q882 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 60000 q121) _ (HeckeWeil.Money.payLeaf 0 60000 q123)
     have q883 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ q882
     have q884 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 50000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + (HeckeWeil.Money.scale 50000
       (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0)))) _ q883
     have q885 := HeckeWeil.Money.payRight _ _ _ q773 _ (HeckeWeil.Money.payRight _ _ _ q694 _ q884)
     have q886 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 1000 q415) (HeckeWeil.Money.Translate.yes _ _ q421 hs)
     have q887 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q881 _ q880) (HeckeWeil.Money.payRight _ _ _ q881 _ q885) q886
     have q888 := HeckeWeil.Money.payRight _ _ _ q117 _ (HeckeWeil.Money.payLeaf 50000 50000 q118)
     have q889 := HeckeWeil.Money.payRight _ _ _ q109 _ (HeckeWeil.Money.payRight _ _ _ q632 _ q888)
     have q890 := HeckeWeil.Money.payRight _ _ _ q773 _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q889)
     have q891 := HeckeWeil.Money.payRight _ _ _ q54 _ (@HeckeWeil.Money.payLeft 50000 q457 _ q63 q58 (@HeckeWeil.Money.payRight 50000 q426 q59 q57 q58 (@HeckeWeil.Money.payLeaf 0 50000 q58)))
     have q892 := HeckeWeil.Money.payRight _ _ _ q873 _ (HeckeWeil.Money.payRight _ _ _ q544 _ q891)
     let q893 := q109 + (q632 + q119) + q125
     let q894 := q773 + q893
     have q895 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q881 _ q890) (HeckeWeil.Money.payLeft _ _ _ q894 _ q892) (HeckeWeil.Money.DB.logPosLe _ _ q388 q448)
     have q896 := HeckeWeil.Money.stepLL _ _ _ q876 (HeckeWeil.Money.stepLL _ _ _ q887 q895)
     let q897 := q544 + q65
     have q898 := HeckeWeil.Money.payLeft _ _ _ q897 _ (@HeckeWeil.Money.payLeft 8027484200000000000000000000000000000000 q854 _ q872 q7 (@HeckeWeil.Money.payLeft 8027484200000000000000000000000000000000 _ _ q153 q7
       (@HeckeWeil.Money.payRight 8027484200000000000000000000000000000000 q130 q133 _ q7 (HeckeWeil.Money.payRight _ _ _ q4 _ q8))))
     have q899 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 8027484200000000000000000000000000000000 _) (HeckeWeil.Money.payLeft _ _ _ q894 _ q898) q475
     have q900 := HeckeWeil.Money.payRight _ _ _ q765 _ (@HeckeWeil.Money.payRight 25000 q102 _ q562 q99 (@HeckeWeil.Money.payLeft 25000 q100 q552 _ q99 (@HeckeWeil.Money.payLeaf 25000 25000 q99)))
     have q901 := HeckeWeil.Money.payLeft _ _ _ q893 _ (HeckeWeil.Money.payRight _ _ _ q772 _ q900)
     let q902 := HeckeWeil.Money.scale 0 1 + q133
     let q903 := q902 + q153
     let q904 := q903 + q872
     let q905 := q904 + q897
     have q906 := HeckeWeil.Money.payLeft _ _ _ q119 _ (@HeckeWeil.Money.payRight 25000 q631 _ q112 q114 (@HeckeWeil.Money.payLeaf 0 25000 q114))
     have q907 := HeckeWeil.Money.payLeft _ _ _ q125 _ (HeckeWeil.Money.payRight _ _ _ q109 _ q906)
     have q908 := HeckeWeil.Money.payRight _ _ _ (q772 + (q765 + (q562 + q102))) _ q907
     have q909 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q905 _ q901) (HeckeWeil.Money.payRight _ _ _ q905 _ q908) (@HeckeWeil.Money.DB.logPosLe _ q113 (@HeckeWeil.Money.DB.Same.pos q95 _
       (@HeckeWeil.Money.DB.scaleSame 99 0 q95) q500) (HeckeWeil.Money.Translate.yes _ _ q654 mesh))
     have q910 := HeckeWeil.Money.payLeft _ _ _ q97 _ (HeckeWeil.Money.payLeaf 0 25000 q93)
     have q911 := HeckeWeil.Money.payRight _ _ _ q765 _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q910)
     have q912 := HeckeWeil.Money.payLeft _ _ _ q126 _ (HeckeWeil.Money.payRight _ _ _ q84 _ q911)
     have q915 := HeckeWeil.Money.payLeft _ _ _ q71 _ (HeckeWeil.Money.payLeaf 25000 35000 q69)
     have q916 := HeckeWeil.Money.payLeft _ _ _ q83 _ (HeckeWeil.Money.payRight _ _ _ q68 _ q915)
     let q917 := q765 + q103
     have q918 := HeckeWeil.Money.payLeft _ _ _ q126 _ (HeckeWeil.Money.payLeft _ _ _ q917 _ q916)
     have q919 := HeckeWeil.Money.payLeft _ _ _ q65 _ (@HeckeWeil.Money.payLeft 35000 q543 _ q522 q34 (@HeckeWeil.Money.payLeft 35000 q455 q35 q542 q34 (@HeckeWeil.Money.payLeaf 0 35000 q34)))
     let q920 := q68 + (HeckeWeil.Money.scale 25000 q69 + q71) + q83 + q917 + q126
     have q921 := HeckeWeil.Money.payLeft _ _ _ q920 _ (HeckeWeil.Money.payRight _ _ _ q904 _ q919)
     have q927 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6932 1) _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast j))
     let q928 := HeckeWeil.Money.scale 0 (Nat.cast k)
     let q929 := HeckeWeil.Money.scale 1 q6 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q930 := HeckeWeil.Money.payLeft _ _ _ (q928 + q929) _ q927
     have q931 := HeckeWeil.Money.payLeft _ _ _ q929 _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast k))
     have q932 := HeckeWeil.Money.payRight 1 (q928 + q929) (HeckeWeil.Money.scale 1 (Nat.cast k) + q929) (HeckeWeil.Money.scale 6932 1 + HeckeWeil.Money.scale 1 (Nat.cast j)) (Nat.cast k) q931
     have q933 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 1 1 q6)
     let q934 := HeckeWeil.Money.scale 6932 1 + HeckeWeil.Money.scale 0 (Nat.cast j)
     have q935 := HeckeWeil.Money.payRight _ _ _ q934 _ (HeckeWeil.Money.payRight _ _ _ q928 _ q933)
     let q937 := HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 0 (Nat.cast j)
     let q938 := HeckeWeil.Money.scale 2 q6
     let q939 := q928 + (q938 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let q940 := q937 + q939
     have q941 := HeckeWeil.Money.payScale 1 6931 q940 (q934 + q939) 1 (@HeckeWeil.Money.payLeft 6931 _ q934 _ _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 6931 _)))
     have q942 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q943 := HeckeWeil.Money.payRight _ _ _ q928 _ (HeckeWeil.Money.payRight _ _ _ q938 _ q942)
     have q944 := HeckeWeil.Money.payScale 1 10000 q940 (q937 + (q928 + (q938 + HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payRight _ _ _ q937 _ q943)
     have q946 := HeckeWeil.Money.payScale 1 6932 q940 (HeckeWeil.Money.scale 6933 1 + HeckeWeil.Money.scale 0 (Nat.cast j) + q939) 1 (@HeckeWeil.Money.payLeft 6932 q937 _ q939 _ (@HeckeWeil.Money.payLeft 6932 _ _ _ _
       (@HeckeWeil.Money.payLeaf 1 6932 _)))
     have q952 := fun (q922 : q6 = q6) (q923 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q924 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q925 : @LE.le ℝ _ 1 (Nat.cast k)) => have q936 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q930 q932) q935
       (HeckeWeil.Money.flipEq _ _ q922) :); have q945 := (HeckeWeil.Money.stepLT _ _ _ q936 (HeckeWeil.Money.payLt _ _ _ _ _ _ q941 q944 q923) :); have q947 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q934 _ q939 _
       (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 6932 1 _))) (@HeckeWeil.Money.payRight 1 q939 _ q934 _ (@HeckeWeil.Money.payLeft 1 q928 _ _ _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast k)))) q925 :); have q951 := (fun
       (q926 : q6 ≤ Nat.cast j) => have q948 := (HeckeWeil.Money.stepLL _ _ _ q947 (@HeckeWeil.Money.payLe 1 _ _ _ q6 _ (@HeckeWeil.Money.payRight 1 _ _ q934 q6 (@HeckeWeil.Money.payRight 1 q929 _ _ q6 q933))
       (@HeckeWeil.Money.payLeft 1 q934 _ _ _ q927) q926) :); have q949 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q944 q946 q924) q948 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q945 q949) :) :);
       (HeckeWeil.Money.refuteLe _ _ q951 :)
     have q953 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast k))
     have q957 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 85000 35000 (Real.log 1))
     have q958 := HeckeWeil.Money.payRight _ _ _ q847 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q957)
     let q959 := q35 + q542 + q522 + q65
     have q960 := HeckeWeil.Money.payLeft _ _ _ q959 _ (HeckeWeil.Money.payRight _ _ _ q903 _ q958)
     have q961 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast j))
     have q962 := HeckeWeil.Money.Translate.unitP _ q961 (HeckeWeil.Money.Translate.yes _ _ q472 hj)
     have q963 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.right (Nat.cast j)) HeckeWeil.Money.DB.onePos q962
     have q964 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q920 _ q960) (@HeckeWeil.Money.payRight 35000 q920 _ _ q69 q918) q963
     have q965 := HeckeWeil.Money.payRight _ _ _ q902 _ (@HeckeWeil.Money.payRight 80274842 q15 _ q11 q14 (@HeckeWeil.Money.payRight 80274842 _ _ q13 q14 (@HeckeWeil.Money.payLeaf 80274842 80274842 q14)))
     let q966 := HeckeWeil.Money.scale 58320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 85000 (Real.log 1) + q30
     let q967 := q847 + q966
     have q968 := HeckeWeil.Money.payLeft _ _ _ q959 _ (HeckeWeil.Money.payLeft _ _ _ q967 _ q965)
     let q969 := q84 + q917 + q126
     let q970 := q902 + q16
     have q971 := HeckeWeil.Money.payScale 40137421 2 (q970 + q967 + q959 + q969) (q903 + q967 + q959 + q969) q14 (HeckeWeil.Money.payLeft _ _ _ q969 _ q968)
     have q972 := HeckeWeil.Money.payRight _ _ _ q970 _ (@HeckeWeil.Money.payLeft 40137421 q847 _ q966 q22 (@HeckeWeil.Money.payRight 40137421 _ q24 q169 q22 (@HeckeWeil.Money.payRight 40137421 q775 q23 q21 q22
       (HeckeWeil.Money.payLeaf 0 40137421 q22))))
     have q973 := HeckeWeil.Money.payLeft _ _ _ q969 _ (HeckeWeil.Money.payLeft _ _ _ q959 _ q972)
     let q975 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q39
     have q980 := fun (q974 : q975 < q88) (q976 : 0 < q22) => have q979 := (fun (q977 : q22 ≤ q814) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q22 q88 (@HeckeWeil.Money.Bridge.right q22) _ q814 q975
       (@HeckeWeil.Money.Bridge.dyadic _ q14 q39 (@HeckeWeil.Money.Bridge.right q14) 1) q976 q977) q974 :); (HeckeWeil.Money.refuteLe _ _ q979 :)
     let q1021 := HeckeWeil.Money.scale 20480000000 q50
     have q1022 := HeckeWeil.Money.payLeft _ _ _ q1021 _ (HeckeWeil.Money.payLeaf 0 40960000 q48)
     let q1023 := HeckeWeil.Money.scale 20480000 q43
     let q1024 := HeckeWeil.Money.scale 20480000 q39
     let q1025 := HeckeWeil.Money.scale 20480000 q41
     let q1026 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0)) + q1025
     let q1027 := q1024 + q1026
     have q1028 := HeckeWeil.Money.payRight _ _ _ q1027 _ (HeckeWeil.Money.payRight _ _ _ q1023 _ q1022)
     let q1029 := HeckeWeil.Money.scale 20480000 q26
     let q1030 := q1029 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let q1031 := HeckeWeil.Money.scale 184320000 (Real.log 1) + q1030
     let q1032 := HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110095112230000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1031
     let q1033 := HeckeWeil.Money.scale 40960000 q56
     let q1034 := HeckeWeil.Money.scale 40960000 q51 + q1033
     let q1035 := HeckeWeil.Money.scale 40960000 q58
     let q1036 := HeckeWeil.Money.scale 20480000 q61
     let q1037 := HeckeWeil.Money.scale 20480000 q60 + q1036
     let q1038 := q1035 + q1037
     let q1039 := HeckeWeil.Money.scale 20480000 q70
     let q1040 := HeckeWeil.Money.scale 20480000 q69 + q1039
     let q1041 := HeckeWeil.Money.scale 20480000 q67 + q1040
     let q1042 := HeckeWeil.Money.scale 20480000 q75
     let q1043 := HeckeWeil.Money.scale 20480000 q79
     let q1044 := q1042 + q1043
     let q1045 := HeckeWeil.Money.scale 61440000 (Real.log ε) + q1044
     let q1046 := q1041 + q1045
     let q1047 := q1034 + q1038 + q1046
     have q1048 := HeckeWeil.Money.payLeft _ _ _ q1047 _ (HeckeWeil.Money.payRight _ _ _ q1032 _ q1028)
     let q1049 := HeckeWeil.Money.scale 20480000 q81
     let q1050 := q1049 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7))
     let q1051 := HeckeWeil.Money.scale 20480000 q86
     let q1052 := HeckeWeil.Money.scale 20480000 q88
     let q1053 := HeckeWeil.Money.scale 20480000 q93
     let q1054 := q1051 + (q1052 + q1053)
     let q1055 := q1050 + q1054
     let q1056 := HeckeWeil.Money.scale 20480000 q96
     let q1057 := HeckeWeil.Money.scale 20480000 q99
     let q1058 := HeckeWeil.Money.scale 20480000 q101
     let q1059 := HeckeWeil.Money.scale 20480000 q106
     let q1060 := HeckeWeil.Money.scale 20480000 q104 + q1059
     let q1061 := HeckeWeil.Money.scale 40960000 (Real.log R) + q1060
     let q1062 := q1056 + (q1057 + q1058) + q1061
     let q1063 := q1055 + q1062
     let q1064 := HeckeWeil.Money.scale 20480000 q111
     let q1065 := HeckeWeil.Money.scale 20480000 q114
     let q1066 := HeckeWeil.Money.scale 40960000 q116
     let q1067 := q1064 + (q1065 + q1066)
     let q1068 := HeckeWeil.Money.scale 40960000 q118
     let q1069 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + HeckeWeil.Money.scale 20480000 q121
     let q1070 := q1068 + q1069
     let q1071 := q1067 + q1070
     let q1072 := HeckeWeil.Money.scale 20480000 q123
     let q1073 := q1072 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)))
     let q1074 := q1073 + (HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0)) + HeckeWeil.Money.scale 430080000
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
     let q1075 := q1071 + q1074
     let q1076 := q1063 + q1075
     have q1077 := HeckeWeil.Money.payRight _ _ _ q1027 _ (@HeckeWeil.Money.payRight 1638400000 _ _ q1023 q50 (@HeckeWeil.Money.payRight 1638400000 q1021 _ q174 q50 (@HeckeWeil.Money.payLeaf 20480000000 1638400000 q50)))
     have q1078 := HeckeWeil.Money.payLeft _ _ _ q1047 _ (HeckeWeil.Money.payRight _ _ _ q1032 _ q1077)
     let q1079 := HeckeWeil.Money.scale 22118400000 q50
     have q1080 := HeckeWeil.Money.payScale 40960000 40 (q1032 + (q1027 + (q1023 + (q174 + q1021))) + q1047 + q1076) (q1032 + (q1027 + (q1023 + (q174 + q1079))) + q1047 + q1076) q50 (HeckeWeil.Money.payLeft _ _ _ q1076 _ q1078)
     have q1082 := HeckeWeil.Money.payLeft _ _ _ q1079 _ (HeckeWeil.Money.payLeaf 0 40960000 q48)
     have q1083 := HeckeWeil.Money.payRight _ _ _ q1027 _ (HeckeWeil.Money.payRight _ _ _ q1023 _ q1082)
     have q1084 := HeckeWeil.Money.payLeft _ _ _ q1047 _ (HeckeWeil.Money.payRight _ _ _ q1032 _ q1083)
     have q1085 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1076 _ q1084)
     have q1086 := HeckeWeil.Money.payLeft _ _ _ q1046 _ (@HeckeWeil.Money.payLeft 40960000 q1034 _ q1038 q51 (@HeckeWeil.Money.payLeft 40960000 _ _ q1033 q51 (@HeckeWeil.Money.payLeaf 40960000 40960000 q51)))
     let q1087 := HeckeWeil.Money.scale 40960000 q48
     let q1088 := q1032 + (q1027 + (q1023 + (q1087 + q1079)))
     have q1089 := HeckeWeil.Money.payLeft _ _ _ q1076 _ (HeckeWeil.Money.payRight _ _ _ q1088 _ q1086)
     let q1091 := HeckeWeil.Money.scale 81920000 q51
     have q1092 := HeckeWeil.Money.payRight _ _ _ q1091 _ (HeckeWeil.Money.payLeaf 0 40960000 q56)
     have q1093 := HeckeWeil.Money.payLeft _ _ _ q1046 _ (HeckeWeil.Money.payLeft _ _ _ q1038 _ q1092)
     have q1094 := HeckeWeil.Money.payLeft _ _ _ q1076 _ (HeckeWeil.Money.payRight _ _ _ q1088 _ q1093)
     let q1095 := q1091 + q196
     have q1096 := HeckeWeil.Money.payScale 20480000 2 (q1088 + (q1095 + q1038 + q1046) + q1076) (q1088 + (q1091 + q1033 + q1038 + q1046) + q1076) q56 q1094
     have q1097 := HeckeWeil.Money.payLeft _ _ _ q1036 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q60)
     have q1098 := HeckeWeil.Money.payRight _ _ _ q1095 _ (HeckeWeil.Money.payRight _ _ _ q1035 _ q1097)
     have q1099 := HeckeWeil.Money.payRight _ _ _ q1088 _ (HeckeWeil.Money.payLeft _ _ _ q1046 _ q1098)
     have q1101 := HeckeWeil.Money.payLeft _ _ _ q1061 _ (@HeckeWeil.Money.payRight 20480000 _ _ q1056 q101 (@HeckeWeil.Money.payRight 20480000 q208 q1058 q1057 q101 (@HeckeWeil.Money.payLeaf 0 20480000 q101)))
     have q1102 := HeckeWeil.Money.payLeft _ _ _ q1075 _ (HeckeWeil.Money.payRight _ _ _ q1055 _ q1101)
     let q1103 := HeckeWeil.Money.scale 40960000 q60 + q1036
     let q1104 := q1095 + (q1035 + q1103)
     let q1105 := q1088 + (q1104 + q1046)
     have q1106 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log R)
     let q1107 := q1057 + q208
     let q1108 := q1056 + q1107
     have q1109 := HeckeWeil.Money.payRight _ _ _ q1108 _ (HeckeWeil.Money.payLeft _ _ _ q1060 _ q1106)
     have q1110 := HeckeWeil.Money.payLeft _ _ _ q1075 _ (HeckeWeil.Money.payRight _ _ _ q1055 _ q1109)
     have q1111 := HeckeWeil.Money.payScale 20480000 2 (q1105 + (q1055 + (q1108 + q1061) + q1075)) (q1105 + (q1055 + (q1108 + (HeckeWeil.Money.scale 81920000 (Real.log R) + q1060)) + q1075)) (Real.log R)
       (HeckeWeil.Money.payRight _ _ _ q1105 _ q1110)
     have q1113 := HeckeWeil.Money.payLeft _ _ _ q1059 _ (HeckeWeil.Money.payLeaf 0 20480000 q104)
     have q1114 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log R)) _ q1113
     have q1115 := HeckeWeil.Money.payRight _ _ _ q1055 _ (HeckeWeil.Money.payRight _ _ _ q1108 _ q1114)
     have q1116 := HeckeWeil.Money.payRight _ _ _ q1105 _ (HeckeWeil.Money.payLeft _ _ _ q1075 _ q1115)
     have q1117 := HeckeWeil.Money.payRight _ _ _ q1104 _ (@HeckeWeil.Money.payRight 61440000 q1045 _ q1041 _ (@HeckeWeil.Money.payLeft 61440000 _ _ q1044 _ (@HeckeWeil.Money.payLeaf 61440000 61440000 _)))
     let q1118 := HeckeWeil.Money.scale 0 q104 + q1059
     let q1119 := q1108 + (HeckeWeil.Money.scale 81920000 (Real.log R) + q1118)
     let q1120 := q1055 + q1119
     let q1121 := q1120 + q1075
     have q1122 := HeckeWeil.Money.payLeft _ _ _ q1121 _ (HeckeWeil.Money.payRight _ _ _ q1088 _ q1117)
     let q1123 := q1104 + (q1041 + (HeckeWeil.Money.scale 122880000 (Real.log ε) + q1044))
     let q1124 := q1088 + q1123 + q1121
     have q1125 := HeckeWeil.Money.payScale 20480000 3 (q1105 + q1121) q1124 (Real.log ε) q1122
     have q1129 := HeckeWeil.Money.payRight _ _ _ q1027 _ (@HeckeWeil.Money.payRight 20480000000 _ _ q1023 q50 (@HeckeWeil.Money.payRight 20480000000 _ q1079 q1087 q50 (@HeckeWeil.Money.payLeaf 1638400000 20480000000 q50)))
     have q1130 := HeckeWeil.Money.payLeft _ _ _ q1123 _ (HeckeWeil.Money.payRight _ _ _ q1032 _ q1129)
     let q1131 := q1087 + HeckeWeil.Money.scale 1638400000 q50
     let q1132 := q1023 + q1131
     let q1133 := q1027 + q1132
     let q1134 := q1032 + q1133 + q1123
     have q1135 := HeckeWeil.Money.payScale 20480000 1000 (q1134 + q1121) q1124 q50 (HeckeWeil.Money.payLeft _ _ _ q1121 _ q1130)
     have q1136 := HeckeWeil.Money.payRight _ _ _ q1067 _ (@HeckeWeil.Money.payRight 20480000 q1069 _ q1068 q121 (@HeckeWeil.Money.payRight 20480000 _ _ _ q121 (@HeckeWeil.Money.payLeaf 20480000 20480000 q121)))
     have q1137 := HeckeWeil.Money.payRight _ _ _ q1120 _ (HeckeWeil.Money.payLeft _ _ _ q1074 _ q1136)
     have q1139 := HeckeWeil.Money.payLeaf 61440000 122880000 (Real.log 1)
     have q1140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110095112230000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q1030 _ q1139)
     have q1141 := HeckeWeil.Money.payLeft _ _ _ q1123 _ (HeckeWeil.Money.payLeft _ _ _ q1133 _ q1140)
     let q1142 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + HeckeWeil.Money.scale 40960000 q121
     let q1143 := q1067 + (q1068 + q1142)
     have q1144 := HeckeWeil.Money.payLeft _ _ _ (q1120 + (q1143 + q1074)) _ q1141
     have q1146 := HeckeWeil.Money.payLeaf 40960000 20480000 (Real.log 1)
     have q1147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110095112230000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q1030 _ q1146)
     have q1148 := HeckeWeil.Money.payLeft _ _ _ q1123 _ (HeckeWeil.Money.payLeft _ _ _ q1133 _ q1147)
     let q1149 := q1072 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)))
     let q1150 := q1149 + (HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0)) + HeckeWeil.Money.scale 430080000
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
     let q1151 := q1143 + q1150
     have q1152 := HeckeWeil.Money.payLeft _ _ _ (q1120 + q1151) _ q1148
     have q1153 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))
     have q1154 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q1153
     have q1155 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1073741823 0)) + HeckeWeil.Money.scale 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ (HeckeWeil.Money.payRight _ _ _ q1072 _ q1154)
     have q1156 := HeckeWeil.Money.payRight _ _ _ q1120 _ (HeckeWeil.Money.payRight _ _ _ q1143 _ q1155)
     have q1157 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110095112230000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 61440000
       (Real.log 1) + q1030) + q1133 + q1123) _ q1156
     have q1158 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1152 (HeckeWeil.Money.payNeg _ _ _ _ q1157)
     have q1159 := HeckeWeil.Money.payLeft _ _ _ q1119 _ (@HeckeWeil.Money.payLeft 20480000 q1050 _ q1054 _ (@HeckeWeil.Money.payRight 20480000 _ _ q1049 _ (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
     let q1160 := HeckeWeil.Money.scale 40960000 (Real.log 1) + q1030
     let q1161 := HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110095112230000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1160 + q1133 + q1123
     have q1162 := HeckeWeil.Money.payRight _ _ _ q1161 _ (HeckeWeil.Money.payLeft _ _ _ q1151 _ q1159)
     have q1164 := HeckeWeil.Money.payLeft _ _ _ q1030 _ (HeckeWeil.Money.payLeaf 0 40960000 (Real.log 1))
     have q1165 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110095112230000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1164
     have q1166 := HeckeWeil.Money.payLeft _ _ _ q1123 _ (HeckeWeil.Money.payLeft _ _ _ q1133 _ q1165)
     let q1167 := q1049 + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7))
     let q1168 := q1167 + q1054
     let q1169 := q1168 + q1119
     let q1170 := q1072 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) + (HeckeWeil.Money.scale 143360000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0)) + HeckeWeil.Money.scale 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
     have q1171 := HeckeWeil.Money.payLeft _ _ _ (q1169 + (q1143 + q1170)) _ q1166
     have q1172 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))
     have q1173 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))) _ q1172
     have q1174 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1073741823 0)) + HeckeWeil.Money.scale 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ (HeckeWeil.Money.payRight _ _ _ q1072 _ q1173)
     have q1175 := HeckeWeil.Money.payRight _ _ _ q1169 _ (HeckeWeil.Money.payRight _ _ _ q1143 _ q1174)
     have q1176 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1161 _ q1175)
     have q1177 := HeckeWeil.Money.payRight _ _ _ q1067 _ (@HeckeWeil.Money.payRight 40960000 q1142 _ q1068 _ (@HeckeWeil.Money.payLeft 40960000 _ _ _ _ (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
     have q1178 := HeckeWeil.Money.payRight _ _ _ q1169 _ (HeckeWeil.Money.payLeft _ _ _ q1170 _ q1177)
     let q1179 := HeckeWeil.Money.scale 0 (Real.log 1) + q1030
     let q1180 := HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110095112230000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1179 + q1133 + q1123
     have q1182 := HeckeWeil.Money.payLeaf 110095112230000 245760000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1183 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 76304870800716 1) _ q1182
     have q1184 := HeckeWeil.Money.payLeft _ _ _ q1133 _ (HeckeWeil.Money.payLeft _ _ _ q1179 _ q1183)
     let q1185 := q1068 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + HeckeWeil.Money.scale 40960000 q121)
     let q1186 := q1067 + q1185
     let q1187 := q1169 + (q1186 + q1150)
     have q1188 := HeckeWeil.Money.payLeft _ _ _ q1187 _ (HeckeWeil.Money.payLeft _ _ _ q1123 _ q1184)
     let q1189 := HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110095357990000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1179 + q1133 + q1123
     have q1190 := HeckeWeil.Money.payScale 40960000 6 (q1180 + q1187) (q1189 + q1187) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1188
     have q1191 := HeckeWeil.Money.payLeaf 143360000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
     have q1192 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0)) + HeckeWeil.Money.scale 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1191
     have q1193 := HeckeWeil.Money.payRight _ _ _ q1186 _ (HeckeWeil.Money.payRight _ _ _ q1149 _ q1192)
     have q1194 := HeckeWeil.Money.payRight _ _ _ q1189 _ (HeckeWeil.Money.payRight _ _ _ q1169 _ q1193)
     have q1198 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1073741823 0)) + HeckeWeil.Money.scale 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ (HeckeWeil.Money.payRight _ _ _ q1072 _ q1154)
     have q1199 := HeckeWeil.Money.payRight _ _ _ q1169 _ (HeckeWeil.Money.payRight _ _ _ q1186 _ q1198)
     have q1200 := HeckeWeil.Money.payLeaf 110095357990000 61440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 76304870800716 1) _ q1200
     have q1202 := HeckeWeil.Money.payLeft _ _ _ q1133 _ (HeckeWeil.Money.payLeft _ _ _ q1179 _ q1201)
     let q1203 := q1169 + (q1186 + (q1073 + (HeckeWeil.Money.scale 184320000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1073741823 0)) + HeckeWeil.Money.scale 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))
     have q1204 := HeckeWeil.Money.payLeft _ _ _ q1203 _ (HeckeWeil.Money.payLeft _ _ _ q1123 _ q1202)
     have q1205 := HeckeWeil.Money.payScale 20480000 3 (q1189 + q1203) (HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110095419430000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1179 + q1133 + q1123 + q1203) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) q1204
     have q1206 := HeckeWeil.Money.payLeft _ _ _ q1030 _ (HeckeWeil.Money.payLeaf 0 20480000 (Real.log 1))
     have q1207 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110095419430000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1206
     have q1208 := HeckeWeil.Money.payLeft _ _ _ q1123 _ (HeckeWeil.Money.payLeft _ _ _ q1133 _ q1207)
     have q1209 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1205 (HeckeWeil.Money.payLeft _ _ _ q1203 _ q1208)
     have q1211 := HeckeWeil.Money.payLeft _ _ _ q1132 _ (@HeckeWeil.Money.payRight 20480000 _ q1026 q1024 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q1025 _ (@HeckeWeil.Money.payLeaf 0 20480000 _)))
     let q1212 := HeckeWeil.Money.scale 20480000 (Real.log 1) + q1030
     let q1213 := HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110095419430000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1212
     have q1214 := HeckeWeil.Money.payLeft _ _ _ q1123 _ (HeckeWeil.Money.payRight _ _ _ q1213 _ q1211)
     have q1215 := HeckeWeil.Money.payLeaf 184320000 102400000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
     have q1216 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0)) + HeckeWeil.Money.scale 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1215
     have q1217 := HeckeWeil.Money.payRight _ _ _ q1186 _ (HeckeWeil.Money.payRight _ _ _ q1073 _ q1216)
     let q1218 := q1024 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0)) + q1025) + q1132
     let q1219 := q1213 + q1218 + q1123
     have q1220 := HeckeWeil.Money.payRight _ _ _ q1219 _ (HeckeWeil.Money.payRight _ _ _ q1169 _ q1217)
     let q1221 := q1169 + (q1186 + (q1073 + (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1073741823 0)) + HeckeWeil.Money.scale 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))
     let q1222 := q1219 + q1221
     have q1223 := HeckeWeil.Money.payScale 20480000 5 (q1219 + q1203) q1222 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) q1220
     have q1224 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0))
     have q1225 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1224
     have q1226 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q1225
     have q1227 := HeckeWeil.Money.payRight _ _ _ q1186 _ (HeckeWeil.Money.payRight _ _ _ q1073 _ q1226)
     have q1228 := HeckeWeil.Money.payRight _ _ _ q1219 _ (HeckeWeil.Money.payRight _ _ _ q1169 _ q1227)
     have q1230 := HeckeWeil.Money.payLeaf 110095419430000 614400000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 76304870800716 1) _ q1230
     have q1232 := HeckeWeil.Money.payLeft _ _ _ q1218 _ (HeckeWeil.Money.payLeft _ _ _ q1212 _ q1231)
     have q1233 := HeckeWeil.Money.payLeft _ _ _ q1221 _ (HeckeWeil.Money.payLeft _ _ _ q1123 _ q1232)
     have q1234 := HeckeWeil.Money.payScale 20480000 30 q1222 (HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110096033830000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1212 + q1218 + q1123 + q1221) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) q1233
     have q1235 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log 1)
     have q1236 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110096033830000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q1030 _ q1235)
     have q1237 := HeckeWeil.Money.payLeft _ _ _ q1123 _ (HeckeWeil.Money.payLeft _ _ _ q1218 _ q1236)
     have q1238 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1234 (HeckeWeil.Money.payLeft _ _ _ q1221 _ q1237)
     have q1240 := HeckeWeil.Money.payLeaf 143360000 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
     have q1241 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0)) + HeckeWeil.Money.scale 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1240
     have q1242 := HeckeWeil.Money.payRight _ _ _ q1186 _ (HeckeWeil.Money.payRight _ _ _ q1073 _ q1241)
     let q1243 := HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110096033830000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1160 + q1218 + q1123
     have q1244 := HeckeWeil.Money.payRight _ _ _ q1243 _ (HeckeWeil.Money.payRight _ _ _ q1169 _ q1242)
     have q1245 := HeckeWeil.Money.payLeaf 430080000 430080000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q1246 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0))) _ q1245
     have q1247 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q1246
     have q1248 := HeckeWeil.Money.payRight _ _ _ q1186 _ (HeckeWeil.Money.payRight _ _ _ q1073 _ q1247)
     have q1249 := HeckeWeil.Money.payRight _ _ _ q1243 _ (HeckeWeil.Money.payRight _ _ _ q1169 _ q1248)
     let q1250 := q1073 + (HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0)) + HeckeWeil.Money.scale 860160000
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
     let q1251 := q1186 + q1250
     let q1252 := q1169 + q1251
     have q1253 := HeckeWeil.Money.payScale 143360000 3 (q1243 + (q1169 + (q1186 + q1074))) (q1243 + q1252) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q1249
     have q1254 := HeckeWeil.Money.payLeaf 40960000 143360000 (Real.log 1)
     have q1255 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110096033830000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q1030 _ q1254)
     have q1256 := HeckeWeil.Money.payLeft _ _ _ q1123 _ (HeckeWeil.Money.payLeft _ _ _ q1218 _ q1255)
     have q1257 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1253 (HeckeWeil.Money.payLeft _ _ _ q1252 _ q1256)
     have q1259 := HeckeWeil.Money.payLeft _ _ _ q1251 _ (@HeckeWeil.Money.payRight 40960000 _ q1119 q1168 _ (@HeckeWeil.Money.payRight 40960000 _ _ q1108 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q1118 _ q1106)))
     let q1260 := HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110096033830000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1031
     let q1261 := q1260 + q1218
     let q1262 := HeckeWeil.Money.scale 81920000 (Real.log ε) + q1044
     let q1263 := q1041 + q1262
     let q1264 := q1104 + q1263
     let q1265 := q1261 + q1264
     have q1266 := HeckeWeil.Money.payRight _ _ _ q1104 _ (@HeckeWeil.Money.payRight 40960000 q1262 _ q1041 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q1044 _ (@HeckeWeil.Money.payLeaf 81920000 40960000 _)))
     have q1267 := HeckeWeil.Money.payLeft _ _ _ q1252 _ (HeckeWeil.Money.payRight _ _ _ q1261 _ q1266)
     have q1268 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1265 _ q1259) q1267
     have q1269 := HeckeWeil.Money.payRight _ _ _ q1065 _ (HeckeWeil.Money.payLeaf 40960000 40960000 q116)
     have q1270 := HeckeWeil.Money.payRight 40960000 (q1065 + q1066) (q1065 + HeckeWeil.Money.scale 81920000 q116) q1064 q116 q1269
     have q1271 := HeckeWeil.Money.payLeft _ _ _ q1250 _ (HeckeWeil.Money.payLeft _ _ _ q1185 _ q1270)
     let q1272 := HeckeWeil.Money.scale 40960000 (Real.log R) + q1118
     let q1273 := q1168 + (q1108 + q1272)
     have q1274 := HeckeWeil.Money.payRight _ _ _ q1265 _ (HeckeWeil.Money.payRight _ _ _ q1273 _ q1271)
     have q1278 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40960000 _ _ q1265 _ (@HeckeWeil.Money.payRight 40960000 _ q1251 q1273 _ (@HeckeWeil.Money.payLeft 40960000 q1143 q1186 q1250 _ q1177))) q1274
     have q1279 := HeckeWeil.Money.payLeft _ _ _ q1250 _ (@HeckeWeil.Money.payRight 40960000 _ _ q1067 q118 (@HeckeWeil.Money.payLeft 40960000 q1068 _ q1142 q118 (@HeckeWeil.Money.payLeaf 40960000 40960000 q118)))
     have q1280 := HeckeWeil.Money.payRight _ _ _ q1265 _ (HeckeWeil.Money.payRight _ _ _ q1273 _ q1279)
     have q1282 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _
       (HeckeWeil.Money.payLeaf 0 20480000 q123)
     have q1283 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 143360000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + (HeckeWeil.Money.scale 20480000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1073741823 0)) + HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ q1282
     let q1284 := HeckeWeil.Money.scale 81920000 q118
     let q1285 := q1284 + q1142
     let q1286 := q1067 + q1285
     have q1287 := HeckeWeil.Money.payRight _ _ _ q1273 _ (HeckeWeil.Money.payRight _ _ _ q1286 _ q1283)
     have q1288 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have q1289 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 184320000 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q1029 _ q1288)
     have q1290 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110096033830000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1289
     have q1291 := HeckeWeil.Money.payLeft _ _ _ q1264 _ (HeckeWeil.Money.payLeft _ _ _ q1218 _ q1290)
     let q1292 := q401 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) + (HeckeWeil.Money.scale 143360000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0)) + HeckeWeil.Money.scale 860160000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))
     let q1293 := q1286 + q1292
     let q1294 := q1273 + q1293
     have q1295 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q26)
     have q1296 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 184320000 (Real.log 1)) _ q1295
     have q1297 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110096033830000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1296
     have q1298 := HeckeWeil.Money.payLeft _ _ _ q1264 _ (HeckeWeil.Money.payLeft _ _ _ q1218 _ q1297)
     have q1299 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1294 _ q1291) (HeckeWeil.Money.payLeft _ _ _ q1294 _ q1298)
     let q1301 := q426 + q1103
     have q1302 := HeckeWeil.Money.payLeft _ _ _ q1301 _ (@HeckeWeil.Money.payLeft 40960000 _ q1091 q196 q51 (@HeckeWeil.Money.payLeaf 40960000 40960000 q51))
     let q1303 := HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110096033830000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 184320000
       (Real.log 1) + (HeckeWeil.Money.scale 40960000 q26 + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))) + q1218
     have q1304 := HeckeWeil.Money.payRight _ _ _ q1303 _ (HeckeWeil.Money.payLeft _ _ _ q1263 _ q1302)
     have q1305 := HeckeWeil.Money.payLeft _ _ _ q1263 _ (@HeckeWeil.Money.payRight 40960000 q1301 _ q1095 q58 (@HeckeWeil.Money.payLeft 40960000 q426 q1035 q1103 q58 (@HeckeWeil.Money.payLeaf 0 40960000 q58)))
     have q1306 := HeckeWeil.Money.payLeft _ _ _ q1294 _ (HeckeWeil.Money.payRight _ _ _ q1303 _ q1305)
     have q1307 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1294 _ q1304) q1306
     have q1308 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 q51) _ (HeckeWeil.Money.payLeaf 0 40960000 q56)
     have q1309 := HeckeWeil.Money.payLeft _ _ _ q1263 _ (HeckeWeil.Money.payLeft _ _ _ q1301 _ q1308)
     have q1310 := HeckeWeil.Money.payLeft _ _ _ q1294 _ (HeckeWeil.Money.payRight _ _ _ q1303 _ q1309)
     have q1312 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 20480000 q41)
     have q1313 := HeckeWeil.Money.payLeft _ _ _ q1132 _ (HeckeWeil.Money.payRight _ _ _ q1024 _ q1312)
     let q1314 := HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110096033830000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 184320000 (Real.log 1) + (q1029 + HeckeWeil.Money.scale 40960000
       (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))
     let q1315 := q1034 + q1301
     let q1316 := q1315 + q1263
     have q1317 := HeckeWeil.Money.payLeft _ _ _ q1316 _ (HeckeWeil.Money.payRight _ _ _ q1314 _ q1313)
     have q1318 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1294 _ q1317) (@HeckeWeil.Money.payLeft 20480000 _ _ q1294 q26 (@HeckeWeil.Money.payLeft 20480000 _ q1303 q1316 q26
       (HeckeWeil.Money.payLeft _ _ _ q1218 _ q1297)))
     have q1319 := HeckeWeil.Money.payRight _ _ _ q1168 _ (@HeckeWeil.Money.payLeft 20480000 q1108 _ q1272 q96 (@HeckeWeil.Money.payLeft 20480000 q1056 _ q1107 q96 (@HeckeWeil.Money.payLeaf 20480000 20480000 q96)))
     let q1320 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0)) + q502
     have q1321 := HeckeWeil.Money.payRight _ _ _ (q1314 + (q1024 + q1320 + q1132) + q1316) _ (HeckeWeil.Money.payLeft _ _ _ q1293 _ q1319)
     have q1323 := HeckeWeil.Money.payLeft _ _ _ q1320 _ (HeckeWeil.Money.payLeaf 0 20480000 q39)
     have q1324 := HeckeWeil.Money.payRight _ _ _ q1314 _ (HeckeWeil.Money.payLeft _ _ _ q1132 _ q1323)
     let q1325 := q1168 + (HeckeWeil.Money.scale 40960000 q96 + q1107 + q1272) + q1293
     have q1326 := HeckeWeil.Money.payLeft _ _ _ q1325 _ (HeckeWeil.Money.payLeft _ _ _ q1316 _ q1324)
     have q1327 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0))
     let q1328 := HeckeWeil.Money.scale 0 q39
     have q1329 := HeckeWeil.Money.payRight _ _ _ q1328 _ (HeckeWeil.Money.payLeft _ _ _ q502 _ q1327)
     have q1330 := HeckeWeil.Money.payRight _ _ _ q1314 _ (HeckeWeil.Money.payLeft _ _ _ q1132 _ q1329)
     have q1331 := HeckeWeil.Money.payLeft _ _ _ q1325 _ (HeckeWeil.Money.payLeft _ _ _ q1316 _ q1330)
     have q1332 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 20480000 q41)
     have q1333 := HeckeWeil.Money.payLeft _ _ _ q1132 _ (HeckeWeil.Money.payRight _ _ _ q1328 _ q1332)
     have q1334 := HeckeWeil.Money.payLeft _ _ _ q1316 _ (HeckeWeil.Money.payRight _ _ _ q1314 _ q1333)
     have q1335 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1331 (HeckeWeil.Money.payLeft _ _ _ q1325 _ q1334)
     let q1340 := q1328 + q1026
     let q1341 := q1340 + q1132
     have q1342 := HeckeWeil.Money.payLeft _ _ _ q1316 _ (HeckeWeil.Money.payLeft _ _ _ q1341 _ q1290)
     have q1343 := HeckeWeil.Money.payRight _ _ _ (q1314 + q1341 + q1316) _ (HeckeWeil.Money.payLeft _ _ _ q1293 _ q1319)
     have q1344 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1294 _ q1342) q1343
     have q1345 := HeckeWeil.Money.payLeft _ _ _ q1272 _ (@HeckeWeil.Money.payRight 20480000 q1107 _ q1056 q99 (@HeckeWeil.Money.payLeft 20480000 q1057 _ q208 q99 (@HeckeWeil.Money.payLeaf 20480000 20480000 q99)))
     have q1346 := HeckeWeil.Money.payLeft _ _ _ q1293 _ (HeckeWeil.Money.payRight _ _ _ q1168 _ q1345)
     let q1347 := q1260 + q1341 + q1316
     have q1349 := HeckeWeil.Money.payRight _ _ _ q1167 _ (@HeckeWeil.Money.payRight 20480000 _ _ q1051 q93 (@HeckeWeil.Money.payRight 20480000 q561 q1053 q1052 q93 (@HeckeWeil.Money.payLeaf 0 20480000 q93)))
     let q1350 := HeckeWeil.Money.scale 40960000 q99
     let q1351 := q1056 + (q1350 + q208) + q1272
     have q1352 := HeckeWeil.Money.payLeft _ _ _ q1293 _ (HeckeWeil.Money.payLeft _ _ _ q1351 _ q1349)
     have q1353 := HeckeWeil.Money.payLeaf 110096033830000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1354 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 76304870800716 1) _ q1353
     have q1355 := HeckeWeil.Money.payLeft _ _ _ q1341 _ (HeckeWeil.Money.payLeft _ _ _ q1031 _ q1354)
     let q1356 := q1052 + q561
     have q1357 := HeckeWeil.Money.payLeft _ _ _ (q1167 + (q1051 + q1356) + q1351 + q1293) _ (HeckeWeil.Money.payLeft _ _ _ q1316 _ q1355)
     have q1358 := HeckeWeil.Money.payLeft _ _ _ q1351 _ (@HeckeWeil.Money.payRight 20480000 _ _ q1167 q86 (@HeckeWeil.Money.payLeft 20480000 q1051 _ q1356 q86 (@HeckeWeil.Money.payLeaf 20480000 20480000 q86)))
     let q1359 := HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110096054310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1031
     let q1360 := q1359 + q1341
     let q1361 := q1360 + q1316
     have q1362 := HeckeWeil.Money.payRight _ _ _ q1361 _ (HeckeWeil.Money.payLeft _ _ _ q1293 _ q1358)
     have q1364 := HeckeWeil.Money.payLeft _ _ _ q1066 _ (HeckeWeil.Money.payLeaf 0 20480000 q114)
     let q1365 := q631 + q1066
     have q1366 := HeckeWeil.Money.payRight 20480000 q1365 (q1065 + q1066) q1064 q114 q1364
     have q1367 := HeckeWeil.Money.payLeft _ _ _ q1292 _ (HeckeWeil.Money.payLeft _ _ _ q1285 _ q1366)
     let q1368 := q1167 + (HeckeWeil.Money.scale 40960000 q86 + q1356)
     have q1369 := HeckeWeil.Money.payRight _ _ _ (q1368 + q1351) _ q1367
     have q1370 := HeckeWeil.Money.payLeft _ _ _ q1272 _ (@HeckeWeil.Money.payRight 20480000 _ _ q1056 q101 (@HeckeWeil.Money.payRight 20480000 q208 q1058 q1350 q101 (@HeckeWeil.Money.payLeaf 0 20480000 q101)))
     let q1371 := q1064 + q1365
     let q1372 := q1371 + q1285 + q1292
     have q1373 := HeckeWeil.Money.payLeft _ _ _ q1372 _ (HeckeWeil.Money.payRight _ _ _ q1368 _ q1370)
     have q1374 := HeckeWeil.Money.payLeft _ _ _ q1292 _ (@HeckeWeil.Money.payLeft 20480000 q1371 _ q1285 q111 (@HeckeWeil.Money.payLeft 20480000 q1064 _ q1365 q111 (@HeckeWeil.Money.payLeaf 20480000 20480000 q111)))
     let q1375 := q1056 + (q1350 + q1058)
     let q1376 := q1375 + q1272
     have q1377 := HeckeWeil.Money.payRight _ _ _ (q1368 + q1376) _ q1374
     have q1378 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1361 _ q1373) (HeckeWeil.Money.payRight _ _ _ q1361 _ q1377)
     have q1380 := HeckeWeil.Money.payLeft _ _ _ q1376 _ (@HeckeWeil.Money.payRight 20480000 _ _ q1167 q86 (@HeckeWeil.Money.payLeft 20480000 q1051 _ q1356 q86 (@HeckeWeil.Money.payLeaf 20480000 20480000 q86)))
     let q1381 := HeckeWeil.Money.scale 40960000 q111 + q1365 + q1285 + q1292
     have q1382 := HeckeWeil.Money.payRight _ _ _ q1361 _ (HeckeWeil.Money.payLeft _ _ _ q1381 _ q1380)
     have q1383 := HeckeWeil.Money.payRight _ _ _ q1167 _ (@HeckeWeil.Money.payRight 20480000 q1356 _ q1051 q88 (@HeckeWeil.Money.payLeft 20480000 q1052 _ q561 q88 (@HeckeWeil.Money.payLeaf 20480000 20480000 q88)))
     have q1384 := HeckeWeil.Money.payLeft _ _ _ q1381 _ (HeckeWeil.Money.payLeft _ _ _ q1376 _ q1383)
     have q1385 := HeckeWeil.Money.payRight _ _ _ q1315 _ (@HeckeWeil.Money.payLeft 20480000 q1041 _ q1262 q67 (@HeckeWeil.Money.payLeft 20480000 _ _ q1040 q67 (@HeckeWeil.Money.payLeaf 20480000 20480000 q67)))
     let q1386 := HeckeWeil.Money.scale 40960000 q88
     let q1387 := q1051 + (q1386 + q561)
     let q1388 := q1167 + q1387
     have q1389 := HeckeWeil.Money.payLeft _ _ _ (q1388 + q1376 + q1381) _ (HeckeWeil.Money.payRight _ _ _ q1360 _ q1385)
     have q1390 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1361 _ q1384) q1389
     have q1392 := HeckeWeil.Money.payLeft _ _ _ q1372 _ (@HeckeWeil.Money.payRight 20480000 q1376 _ q1388 q104 (@HeckeWeil.Money.payRight 20480000 q1272 q1061 q1375 q104 (@HeckeWeil.Money.payRight 20480000 q1118 q1060 _ q104 q1113)))
     let q1393 := q1315 + (HeckeWeil.Money.scale 40960000 q67 + q1040 + q1262)
     let q1394 := q1360 + q1393
     have q1395 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 q104) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q106)
     have q1396 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log R)) _ q1395
     have q1397 := HeckeWeil.Money.payRight _ _ _ q1388 _ (HeckeWeil.Money.payRight _ _ _ q1375 _ q1396)
     have q1398 := HeckeWeil.Money.payRight _ _ _ q1394 _ (HeckeWeil.Money.payLeft _ _ _ q1372 _ q1397)
     have q1399 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1394 _ q1392) q1398
     have q1403 := HeckeWeil.Money.payRight _ _ _ q1359 _ (@HeckeWeil.Money.payRight 20480000 q1132 _ q1340 q43 (@HeckeWeil.Money.payLeft 20480000 q1023 _ q1131 q43 (@HeckeWeil.Money.payLeaf 20480000 20480000 q43)))
     let q1404 := q1375 + q1061
     let q1405 := q1388 + q1404 + q1372
     have q1406 := HeckeWeil.Money.payLeft _ _ _ q1405 _ (HeckeWeil.Money.payLeft _ _ _ q1393 _ q1403)
     have q1407 := HeckeWeil.Money.payLeft _ _ _ q1039 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q69)
     have q1408 := HeckeWeil.Money.payRight 20480000 q1040 (HeckeWeil.Money.scale 40960000 q69 + q1039) (HeckeWeil.Money.scale 40960000 q67) q69 q1407
     have q1409 := HeckeWeil.Money.payRight _ _ _ q1315 _ (HeckeWeil.Money.payLeft _ _ _ q1262 _ q1408)
     let q1410 := q1359 + (q1340 + (HeckeWeil.Money.scale 40960000 q43 + q1131))
     have q1411 := HeckeWeil.Money.payLeft _ _ _ q1405 _ (HeckeWeil.Money.payRight _ _ _ q1410 _ q1409)
     have q1413 := HeckeWeil.Money.payRight _ _ _ q1034 _ (@HeckeWeil.Money.payRight 20480000 q1103 _ q426 q61 (@HeckeWeil.Money.payRight 20480000 q1036 _ _ q61 (@HeckeWeil.Money.payLeaf 20480000 20480000 q61)))
     have q1414 := HeckeWeil.Money.payRight _ _ _ q1410 _ (HeckeWeil.Money.payLeft _ _ _ q1263 _ q1413)
     have q1416 := HeckeWeil.Money.payLeaf 61440000 20480000 (Real.log ε)
     have q1417 := HeckeWeil.Money.payRight _ _ _ q1041 _ (HeckeWeil.Money.payLeft _ _ _ q1044 _ q1416)
     have q1418 := HeckeWeil.Money.payRight _ _ _ q1410 _ (HeckeWeil.Money.payRight _ _ _ q1315 _ q1417)
     have q1419 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1405 _ q1418) (HeckeWeil.Money.payLeft _ _ _ q1405 _ q1414)
     have q1420 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 q69) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q70)
     have q1421 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 q67) _ q1420
     have q1422 := HeckeWeil.Money.payRight _ _ _ q1315 _ (HeckeWeil.Money.payLeft _ _ _ q1045 _ q1421)
     have q1423 := HeckeWeil.Money.payLeft _ _ _ q1405 _ (HeckeWeil.Money.payRight _ _ _ q1410 _ q1422)
     have q1425 := HeckeWeil.Money.payRight _ _ _ q1410 _ (@HeckeWeil.Money.payLeft 20480000 _ q1315 q1046 q60 (@HeckeWeil.Money.payRight 20480000 _ q1301 q1034 q60 (@HeckeWeil.Money.payRight 20480000 q1037 q1103 q426 q60 q1097)))
     have q1426 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1405 _ q1425) q1423
     have q1427 := HeckeWeil.Money.payLeft _ _ _ q1043 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q75)
     have q1428 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log ε)) _ q1427
     let q1429 := q1034 + (q426 + q1037)
     have q1430 := HeckeWeil.Money.payRight _ _ _ q1429 _ (HeckeWeil.Money.payRight _ _ _ q1041 _ q1428)
     have q1431 := HeckeWeil.Money.payLeft _ _ _ q1405 _ (HeckeWeil.Money.payRight _ _ _ q1410 _ q1430)
     have q1433 := HeckeWeil.Money.payRight _ _ _ q1042 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q79)
     have q1434 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61440000 (Real.log ε)) _ q1433
     have q1435 := HeckeWeil.Money.payRight _ _ _ q1429 _ (HeckeWeil.Money.payRight _ _ _ q1041 _ q1434)
     have q1436 := HeckeWeil.Money.payLeft _ _ _ q1405 _ (HeckeWeil.Money.payRight _ _ _ q1360 _ q1435)
     have q1440 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7))
     have q1441 := HeckeWeil.Money.payLeft _ _ _ q1387 _ (HeckeWeil.Money.payRight _ _ _ q1049 _ q1440)
     have q1442 := HeckeWeil.Money.payLeft _ _ _ q1372 _ (HeckeWeil.Money.payLeft _ _ _ q1404 _ q1441)
     let q1443 := q1429 + q1046
     let q1444 := q1360 + q1443
     have q1445 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1444 _ q1442) q1436
     have q1446 := HeckeWeil.Money.payLeft _ _ _ q1404 _ (@HeckeWeil.Money.payLeft 20480000 q1050 _ q1387 q81 (@HeckeWeil.Money.payLeft 20480000 q1049 _ _ q81 (@HeckeWeil.Money.payLeaf 20480000 20480000 q81)))
     have q1447 := HeckeWeil.Money.payRight _ _ _ q1444 _ (HeckeWeil.Money.payLeft _ _ _ q1372 _ q1446)
     have q1449 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 110096054310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 76304870800716 1)
     have q1450 := HeckeWeil.Money.payLeft _ _ _ q1341 _ (HeckeWeil.Money.payLeft _ _ _ q1031 _ q1449)
     let q1451 := HeckeWeil.Money.scale 40960000 q81 + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7)) + q1387
     let q1452 := q1451 + q1404
     let q1453 := q1452 + q1372
     have q1454 := HeckeWeil.Money.payLeft _ _ _ q1453 _ (HeckeWeil.Money.payLeft _ _ _ q1443 _ q1450)
     let q1455 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110096054310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1031 + q1341 + q1443 + q1453
     have q1456 := HeckeWeil.Money.payScale 11009215236 6931 q1455 (q1444 + q1453) 1 q1454
     have q1457 := HeckeWeil.Money.payLeaf 110096054310000 110092152360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1458 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q1457
     have q1459 := HeckeWeil.Money.payLeft _ _ _ q1341 _ (HeckeWeil.Money.payLeft _ _ _ q1031 _ q1458)
     have q1460 := HeckeWeil.Money.payLeft _ _ _ q1453 _ (HeckeWeil.Money.payLeft _ _ _ q1443 _ q1459)
     let q1461 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 220188206670000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1031 + q1341 + q1443 + q1453
     have q1462 := HeckeWeil.Money.payScale 11009215236 10000 q1455 q1461 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1460
     have q1464 := HeckeWeil.Money.payLeaf 110111936040000 110076270630000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1465 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q1464
     have q1466 := HeckeWeil.Money.payLeft _ _ _ q1341 _ (HeckeWeil.Money.payLeft _ _ _ q1031 _ q1465)
     have q1467 := HeckeWeil.Money.payLeft _ _ _ q1453 _ (HeckeWeil.Money.payLeft _ _ _ q1443 _ q1466)
     let q1468 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 110111936040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1031 + q1341 + q1443 + q1453
     have q1469 := HeckeWeil.Money.payScale 11007627063 10000 q1468 q1461 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1467
     have q1470 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 110111936040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 76304870800716 1)
     have q1471 := HeckeWeil.Money.payLeft _ _ _ q1341 _ (HeckeWeil.Money.payLeft _ _ _ q1031 _ q1470)
     have q1472 := HeckeWeil.Money.payLeft _ _ _ q1453 _ (HeckeWeil.Money.payLeft _ _ _ q1443 _ q1471)
     have q1473 := HeckeWeil.Money.payScale 11007627063 6932 q1468 (HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110111936040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1031 + q1341 + q1443 + q1453) 1 q1472
     have q1475 := HeckeWeil.Money.payLeaf 110093094440000 18841600000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1476 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 76304870800716 1) _ q1475
     have q1477 := HeckeWeil.Money.payLeft _ _ _ q1341 _ (HeckeWeil.Money.payLeft _ _ _ q1031 _ q1476)
     have q1478 := HeckeWeil.Money.payLeft _ _ _ q1453 _ (HeckeWeil.Money.payLeft _ _ _ q1443 _ q1477)
     have q1479 := HeckeWeil.Money.payRight _ _ _ q1340 _ (@HeckeWeil.Money.payRight 18841600000 q1131 _ q1023 q50 (@HeckeWeil.Money.payRight 18841600000 _ q1021 q1087 q50 (@HeckeWeil.Money.payLeaf 1638400000 18841600000 q50)))
     let q1480 := HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110093094440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1031
     have q1481 := HeckeWeil.Money.payLeft _ _ _ q1443 _ (HeckeWeil.Money.payRight _ _ _ q1480 _ q1479)
     have q1483 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q121)
     have q1484 := HeckeWeil.Money.payRight _ _ _ q1371 _ (HeckeWeil.Money.payRight _ _ _ q1284 _ q1483)
     have q1485 := HeckeWeil.Money.payRight _ _ _ q1452 _ (HeckeWeil.Money.payLeft _ _ _ q1292 _ q1484)
     let q1486 := q1023 + (q1087 + q1021)
     let q1487 := q1340 + q1486
     let q1488 := q1480 + q1487
     let q1489 := q1488 + q1443
     have q1493 := HeckeWeil.Money.payLeft _ _ _ q1250 _ (@HeckeWeil.Money.payRight 40960000 q1070 _ q1371 q118 (@HeckeWeil.Money.payLeft 40960000 q1068 q1284 q1069 q118 (@HeckeWeil.Money.payLeaf 40960000 40960000 q118)))
     have q1494 := HeckeWeil.Money.payRight _ _ _ q1489 _ (HeckeWeil.Money.payRight _ _ _ q1452 _ q1493)
     have q1495 := HeckeWeil.Money.payLeft _ _ _ q1046 _ (@HeckeWeil.Money.payRight 40960000 _ q1038 q1034 q58 (@HeckeWeil.Money.payLeft 40960000 q426 q1035 q1037 q58 (@HeckeWeil.Money.payLeaf 0 40960000 q58)))
     let q1496 := q1371 + q1070 + q1250
     have q1497 := HeckeWeil.Money.payLeft _ _ _ (q1452 + q1496) _ (HeckeWeil.Money.payRight _ _ _ q1488 _ q1495)
     have q1499 := HeckeWeil.Money.payLeft _ _ _ q1058 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q99)
     have q1500 := HeckeWeil.Money.payLeft _ _ _ q1061 _ (HeckeWeil.Money.payRight _ _ _ q1056 _ q1499)
     have q1501 := HeckeWeil.Money.payLeft _ _ _ q1496 _ (HeckeWeil.Money.payRight _ _ _ q1451 _ q1500)
     let q1502 := q1488 + q1047
     have q1503 := HeckeWeil.Money.payRight _ _ _ (q1451 + q1062) _ (@HeckeWeil.Money.payLeft 20480000 _ q1071 q1250 q114 (@HeckeWeil.Money.payLeft 20480000 q1371 q1067 q1070 q114 q1366))
     have q1505 := HeckeWeil.Money.payLeft _ _ _ q1062 _ (@HeckeWeil.Money.payLeft 20480000 q1050 _ q1387 q81 (@HeckeWeil.Money.payLeft 20480000 q1049 _ _ q81 (@HeckeWeil.Money.payLeaf 20480000 20480000 q81)))
     let q1506 := q1071 + q1250
     have q1507 := HeckeWeil.Money.payRight _ _ _ q1502 _ (HeckeWeil.Money.payLeft _ _ _ q1506 _ q1505)
     have q1508 := HeckeWeil.Money.payRight _ _ _ q1386 _ (HeckeWeil.Money.payLeaf 0 20480000 q93)
     have q1509 := HeckeWeil.Money.payRight 20480000 (q1386 + q561) (q1386 + q1053) q1051 q93 q1508
     have q1510 := HeckeWeil.Money.payLeft _ _ _ q1062 _ (HeckeWeil.Money.payRight _ _ _ q1050 _ q1509)
     have q1511 := HeckeWeil.Money.payRight _ _ _ q1502 _ (HeckeWeil.Money.payLeft _ _ _ q1506 _ q1510)
     have q1513 := HeckeWeil.Money.payLeft _ _ _ q1053 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q88)
     have q1514 := HeckeWeil.Money.payRight 20480000 (q1052 + q1053) (q1386 + q1053) q1051 q88 q1513
     have q1515 := HeckeWeil.Money.payLeft _ _ _ q1062 _ (HeckeWeil.Money.payRight _ _ _ q1050 _ q1514)
     have q1516 := HeckeWeil.Money.payRight _ _ _ q1502 _ (HeckeWeil.Money.payLeft _ _ _ q1506 _ q1515)
     have q1517 := HeckeWeil.Money.payLeaf 110093094440000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1518 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 76304870800716 1) _ q1517
     have q1519 := HeckeWeil.Money.payLeft _ _ _ q1487 _ (HeckeWeil.Money.payLeft _ _ _ q1031 _ q1518)
     let q1520 := q1063 + q1506
     have q1521 := HeckeWeil.Money.payLeft _ _ _ q1520 _ (HeckeWeil.Money.payLeft _ _ _ q1047 _ q1519)
     let q1522 := HeckeWeil.Money.scale 76304870800716 1 + HeckeWeil.Money.scale 110093114920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1031
     have q1523 := HeckeWeil.Money.payScale 20480000 1 (q1502 + q1520) (q1522 + q1487 + q1047 + q1520) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1521
     have q1524 := HeckeWeil.Money.payLeft _ _ _ q1047 _ (@HeckeWeil.Money.payRight 20480000 q1487 _ q1522 q39 (@HeckeWeil.Money.payLeft 20480000 q1340 q1027 q1486 q39 (@HeckeWeil.Money.payLeft 20480000 q1328 q1024 q1026 q39
       (HeckeWeil.Money.payLeaf 0 20480000 q39))))
     have q1525 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1523 (HeckeWeil.Money.payLeft _ _ _ q1520 _ q1524)
     let q1527 := q1027 + q1486
     let q1528 := q1522 + q1527 + q1047
     let q1529 := q1528 + q1076
     have q1530 := HeckeWeil.Money.payScale 105000 4096 q1529 (q1528 + q1520) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (@HeckeWeil.Money.payRight 430080000 q1076 q1520 _ _ (@HeckeWeil.Money.payRight 430080000 q1075 q1506 q1063 _
       (@HeckeWeil.Money.payRight 430080000 q1074 q1250 q1071 _ (HeckeWeil.Money.payRight _ _ _ q1073 _ q1247))))
     have q1531 := HeckeWeil.Money.payLeaf 110093114920000 1997310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1532 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 76304870800716 1) _ q1531
     have q1533 := HeckeWeil.Money.payLeft _ _ _ q1527 _ (HeckeWeil.Money.payLeft _ _ _ q1031 _ q1532)
     have q1534 := HeckeWeil.Money.payLeft _ _ _ q1076 _ (HeckeWeil.Money.payLeft _ _ _ q1047 _ q1533)
     have q1535 := HeckeWeil.Money.payScale 105000 19022 q1529 (q1032 + q1527 + q1047 + q1076) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1534
     have q1542 := fun (q981 : q81 < q93) (q982 : q81 = Real.log (HeckeWeil.Money.NormLemma.qp 0 7) + q79) (q983 : q79 = q43 + q75) (q984 : q75 = q60 + q70) (q985 : q70 = Real.log ε + q61) (q986 : q61 = q67 + q69) (q987 : q106 = q43 + q69)
       (q988 : q111 = q104 + q106) (q989 : q86 = q88 + q67) (q990 : q114 = q101 + q111) (q991 : q93 = Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q86) (q992 : q99 ≤ q114) (q993 : q99 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q96)
       (q994 : q39 = Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0) + q41) (q995 : q96 = q41 + q26) (q996 : q56 = q51 + q58) (q997 : q123 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q26) (q998 : q118 ≤ q58)
       (q999 : q118 = Real.log (HeckeWeil.Money.NormLemma.qp 0 999999) + q116) (q1000 : q121 ≤ q123) (q1001 : q116 = Real.log R + Real.log ε) (q1002 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ q50) (q1003 : HeckeWeil.Money.scale 4096
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1004 : Real.log (HeckeWeil.Money.NormLemma.qp 15624 0) = HeckeWeil.Money.scale 3 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (q1005 : Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0) = HeckeWeil.Money.scale 30 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1006 : Real.log
       (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0) = HeckeWeil.Money.scale 5 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1073741823 0)) (q1007 : Real.log
       (HeckeWeil.Money.NormLemma.qp 7 0) = HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1008 : Real.log (HeckeWeil.Money.NormLemma.qp 999999 0) = HeckeWeil.Money.scale 6 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) (q1009 : Real.log (HeckeWeil.Money.NormLemma.qp 0 999999) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) (q1010 : Real.log
       (HeckeWeil.Money.NormLemma.qp 0 7) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) (q1011 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
       (q1012 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1013 : Real.log 1 = 0) (q1014 : q121 = HeckeWeil.Money.scale 1000 q50) (q1015 : q104 = HeckeWeil.Money.scale 3
       (Real.log ε)) (q1016 : q101 = HeckeWeil.Money.scale 2 (Real.log R)) (q1017 : q60 = HeckeWeil.Money.scale 2 q56) (q1018 : q51 = -q48) (q1019 : q48 = HeckeWeil.Money.scale 40 q50) => have q1081 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ q1076 _ q1048) q1080 (HeckeWeil.Money.weakenEq _ _ q1019) :); have q1090 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1085 q1089 (HeckeWeil.Money.flipEq _ _ q1018) :);
       have q1100 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1096 (HeckeWeil.Money.payLeft _ _ _ q1076 _ q1099) (@HeckeWeil.Money.flipEq q60 _ q1017) :); have q1112 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ q1105 _ q1102) q1111 (HeckeWeil.Money.weakenEq _ _ q1016) :); have q1126 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1116 q1125 (HeckeWeil.Money.weakenEq _ _ q1015) :);
       have q1127 := (HeckeWeil.Money.stepLL _ _ _ q1100 (HeckeWeil.Money.stepLL _ _ _ q1112 q1126) :); have q1128 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1081 q1090) q1127 :);
       have q1138 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1135 (HeckeWeil.Money.payRight _ _ _ q1134 _ q1137) (HeckeWeil.Money.flipEq _ _ q1014) :); have q1145 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1144
       (@HeckeWeil.Money.payZero 122880000 _) (HeckeWeil.Money.weakenEq _ _ q1013) :); have q1163 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1158 q1162 (@HeckeWeil.Money.flipEq _ _ q1010) :); have q1181 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1171 q1176) (HeckeWeil.Money.payRight _ _ _ q1180 _ q1178) (@HeckeWeil.Money.flipEq _ _ q1009) :); have q1195 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40960000 _ _ q1180 _
       (@HeckeWeil.Money.payRight 40960000 _ _ q1169 _ (@HeckeWeil.Money.payRight 40960000 q1150 q1170 _ _ q1174))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1190 q1194) (@HeckeWeil.Money.weakenEq _ _ q1008) :);
       have q1196 := (HeckeWeil.Money.stepLL _ _ _ q1163 (HeckeWeil.Money.stepLL _ _ _ q1181 q1195) :); have q1197 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1138 q1145) q1196 :);
       have q1210 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1189 _ q1199) q1209 (@HeckeWeil.Money.weakenEq _ _ q1007) :); have q1229 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ q1203 _ q1214) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1223 q1228) (@HeckeWeil.Money.weakenEq _ _ q1006) :); have q1239 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1228 q1238
       (@HeckeWeil.Money.weakenEq _ _ q1005) :); have q1258 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1244 q1257 (@HeckeWeil.Money.weakenEq _ _ q1004) :); have q1275 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1268 q1274
       (HeckeWeil.Money.flipEq _ _ q1001) :); have q1276 := (HeckeWeil.Money.stepLL _ _ _ q1239 (HeckeWeil.Money.stepLL _ _ _ q1258 q1275) :); have q1277 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1210 q1229) q1276 :);
       have q1281 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1278 q1280 (@HeckeWeil.Money.flipEq q118 _ q999) :); have q1300 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1265 _ q1287) q1299
       (@HeckeWeil.Money.weakenEq q123 _ q997) :); have q1311 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1307 q1310 (@HeckeWeil.Money.flipEq q56 _ q996) :); have q1322 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1318 q1321
       (@HeckeWeil.Money.flipEq q96 _ q995) :); have q1336 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1326 q1335 (@HeckeWeil.Money.weakenEq q39 _ q994) :); have q1337 := (HeckeWeil.Money.stepLL _ _ _ q1311
       (HeckeWeil.Money.stepLL _ _ _ q1322 q1336) :); have q1338 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1281 q1300) q1337 :); have q1339 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1128 q1197)
       (HeckeWeil.Money.stepLL _ _ _ q1277 q1338) :); have q1348 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1344 (HeckeWeil.Money.payRight _ _ _ q1347 _ q1346) (@HeckeWeil.Money.flipEq q99 _ q993) :);
       have q1363 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1347 _ q1352) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1357 q1362) (@HeckeWeil.Money.weakenEq q93 _ q991) :);
       have q1379 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1361 _ q1369) q1378 (@HeckeWeil.Money.weakenEq q114 _ q990) :); have q1391 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1382 q1390
       (@HeckeWeil.Money.weakenEq q86 _ q989) :); have q1400 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 _ _ _ q111 (@HeckeWeil.Money.payRight 20480000 q1372 q1381 _ q111 q1374)) q1399
       (@HeckeWeil.Money.weakenEq q111 _ q988) :); have q1401 := (HeckeWeil.Money.stepLL _ _ _ q1379 (HeckeWeil.Money.stepLL _ _ _ q1391 q1400) :); have q1402 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ q1348 q1363) q1401 :); have q1412 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1398 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1406 q1411) (@HeckeWeil.Money.weakenEq q106 _ q987) :);
       have q1415 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payPlus 20480000 _ _ _ q67 q69 (@HeckeWeil.Money.payLeft 20480000 _ _ q1405 q67 (@HeckeWeil.Money.payRight 20480000 q1316 q1393 q1410 q67 q1385)) q1411)
       (HeckeWeil.Money.payLeft _ _ _ q1405 _ q1414) (HeckeWeil.Money.flipEq _ _ q986) :); have q1424 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1419 q1423 (@HeckeWeil.Money.flipEq q70 _ q985) :);
       have q1432 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1426 q1431 (@HeckeWeil.Money.flipEq q75 _ q984) :); have q1437 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payPlus 20480000 _ _ _ q43 q75
       (@HeckeWeil.Money.payLeft 20480000 _ _ q1405 q43 (@HeckeWeil.Money.payLeft 20480000 q1360 q1410 _ q43 q1403)) q1431) q1436 (@HeckeWeil.Money.flipEq q79 _ q983) :); have q1438 := (HeckeWeil.Money.stepLL _ _ _ q1424
       (HeckeWeil.Money.stepLL _ _ _ q1432 q1437) :); have q1439 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1412 q1415) q1438 :); have q1448 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1445 q1447
       (@HeckeWeil.Money.flipEq q81 _ q982) :); have q1463 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1456 q1462 q1012 :); have q1474 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1469 q1473 q1011 :);
       have q1482 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1478 (HeckeWeil.Money.payLeft _ _ _ q1453 _ q1481) q1002 :); have q1490 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1489 _ q1485)
       (@HeckeWeil.Money.payRight 20480000 _ _ q1489 q123 (@HeckeWeil.Money.payRight 20480000 _ _ q1452 q123 (@HeckeWeil.Money.payRight 20480000 q1292 q1250 _ q123 q1283))) q1000 :); have q1491 := (HeckeWeil.Money.stepTL _ _ _ q1474
       (HeckeWeil.Money.stepLL _ _ _ q1482 q1490) :); have q1492 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1448 q1463) q1491 :); have q1498 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1494 q1497 q998 :);
       have q1504 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1502 _ q1501) (HeckeWeil.Money.payRight _ _ _ q1502 _ q1503) q992 :); have q1512 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1507 q1511 q981 :);
       have q1536 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1530 q1535 q1003 :); have q1541 := (fun (q1020 : q88 ≤ q975) => have q1526 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1516 q1525 q1020 :);
       have q1537 := (HeckeWeil.Money.stepTL _ _ _ q1512 (HeckeWeil.Money.stepLL _ _ _ q1526 q1536) :); have q1538 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1498 q1504) q1537 :);
       have q1539 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1402 q1439) (HeckeWeil.Money.stepTT _ _ _ q1492 q1538) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1339 q1539) :) :);
       (HeckeWeil.Money.refuteLe _ _ q1541 :)
     have q1545 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
     have q1546 := HeckeWeil.Money.LogConst.splitLog 15624 24 3 0 rfl
     have q1547 := HeckeWeil.Money.LogConst.splitLog 1073741823 1 30 0 rfl
     have q1548 := HeckeWeil.Money.LogConst.splitLog 999999999999999999999999999999 15624 5 1073741823 rfl
     have q1549 := HeckeWeil.Money.LogConst.splitLog 999999 1 6 15624 rfl
     have q1556 := fun (q1551 : 0 < q85) (q1552 : @LE.le ℝ _ 0 (Nat.cast k)) => have q1555 := (fun (q1553 : q22 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q1553 q1552) q1551 :); (HeckeWeil.Money.refuteLe _ _ q1555 :)
     have q1560 := HeckeWeil.Money.payLeft _ _ _ (q169 + q24 + q966) _ (@HeckeWeil.Money.payLeft 40137421 q902 _ q16 _ (@HeckeWeil.Money.payLeft 40137421 _ _ q133 _ (@HeckeWeil.Money.payLeaf 0 40137421 _)))
     have q1561 := HeckeWeil.Money.payLeft _ _ _ q969 _ (HeckeWeil.Money.payLeft _ _ _ q959 _ q1560)
     have q1562 := HeckeWeil.Money.payLeft _ _ _ q959 _ (@HeckeWeil.Money.payRight 40137421 _ _ q134 q18 (@HeckeWeil.Money.payLeft 40137421 _ q25 q966 q18 (@HeckeWeil.Money.payLeft 40137421 q169 q19 q24 q18
       (HeckeWeil.Money.payLeaf 0 40137421 q18))))
     have q1567 := fun (q1563 : -(1 + 1) < q18) => have q1566 := (fun (q1564 : q18 < -1) => have q1565 := (HeckeWeil.Money.Translate.twoN _ (@HeckeWeil.Money.Translate.zWhole _ q18 q584) q1564 :);
       (HeckeWeil.Money.badPair _ _ q1563 q1565 :) :); (HeckeWeil.Money.refuteLt _ _ q1566 :)
     let q1574 := HeckeWeil.Money.scale 2 q17
     have q1575 := HeckeWeil.Money.payLeft _ _ _ q1574 _ (HeckeWeil.Money.payLeaf 2 2 q14)
     have q1576 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1) _ q1575
     let q1577 := HeckeWeil.Money.scale 1 q22
     let q1578 := q826 + (q797 + q1577)
     have q1579 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1578 _ q1576)
     let q1580 := HeckeWeil.Money.scale 4 q14
     have q1581 := HeckeWeil.Money.payRight _ _ _ q1580 _ (HeckeWeil.Money.payLeaf 2 2 q17)
     have q1582 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1) _ q1581
     have q1584 := HeckeWeil.Money.payLeft _ _ _ q1577 _ (HeckeWeil.Money.payLeaf 0 1 q20)
     have q1585 := HeckeWeil.Money.payRight 1 (q161 + q1577) (q797 + q1577) q826 q20 q1584
     let q1586 := HeckeWeil.Money.scale 2 1 + (q1580 + HeckeWeil.Money.scale 4 q17)
     have q1588 := HeckeWeil.Money.payRight _ _ _ q161 _ (HeckeWeil.Money.payLeaf 0 1 q22)
     have q1589 := HeckeWeil.Money.payRight 1 (q161 + q775) (q161 + q1577) q796 q22 q1588
     let q1592 := q797 + q775
     have q1593 := HeckeWeil.Money.payLeft _ _ _ q1592 _ (HeckeWeil.Money.payLeaf 1 2 q18)
     let q1594 := q1580 + q1574
     have q1595 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1 + q1594) _ q1593
     have q1596 := HeckeWeil.Money.payLeft _ _ _ q1594 _ (HeckeWeil.Money.payLeaf 2 2 1)
     let q1597 := HeckeWeil.Money.scale 3 q18
     let q1598 := q1597 + q1592
     have q1599 := HeckeWeil.Money.payLeft 2 (HeckeWeil.Money.scale 2 1 + q1594) (HeckeWeil.Money.scale 4 1 + q1594) q1598 1 q1596
     let q1601 := HeckeWeil.Money.scale 4 1 + (q814 + q1574)
     have q1602 := HeckeWeil.Money.payScale 1 2 (q1601 + q1598) (HeckeWeil.Money.scale 4 1 + q1594 + q1598) q14 (@HeckeWeil.Money.payLeft 2 _ _ q1598 q14 (@HeckeWeil.Money.payRight 2 _ q1594 _ q14 q1575))
     have q1603 := HeckeWeil.Money.payRight _ _ _ q797 _ (HeckeWeil.Money.payLeaf 0 1 q22)
     have q1604 := HeckeWeil.Money.payRight _ _ _ q1601 _ (HeckeWeil.Money.payRight _ _ _ q1597 _ q1603)
     have q1606 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q1578 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 2 1 _))) (@HeckeWeil.Money.payLeft 1 _ q1601 q1578 _
       (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 3 1 _)))
     have q1611 := fun (q1568 : q22 = q20) (q1569 : q814 < q22) (q1570 : q20 = q20) (q1571 : q17 < q18 + 1) (q1572 : q17 = q17) => have q1583 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1579 (HeckeWeil.Money.payLeft _ _ _ q1578 _ q1582)
       (HeckeWeil.Money.flipEq _ _ q1572) :); have q1587 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1586 _ q1585) (@HeckeWeil.Money.payNeg 1 _ _ q18 (@HeckeWeil.Money.payRight 1 _ _ q1586 q18
       (@HeckeWeil.Money.payLeft 1 q796 q826 _ q18 (HeckeWeil.Money.payLeaf 1 1 q18)))) (HeckeWeil.Money.weakenEq _ _ q1570) :); have q1590 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1586 _ q1589)
       (@HeckeWeil.Money.payRight 1 _ _ q1586 q20 (@HeckeWeil.Money.payRight 1 _ _ q796 q20 (@HeckeWeil.Money.payLeft 1 q161 q797 q775 q20 (HeckeWeil.Money.payLeaf 0 1 q20)))) (HeckeWeil.Money.weakenEq _ _ q1568) :);
       have q1591 := (HeckeWeil.Money.stepLL _ _ _ q1583 (HeckeWeil.Money.stepLL _ _ _ q1587 q1590) :); have q1600 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ q1586 _ q17 q1582)
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1595 q1599) q1571 :); have q1605 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1602 q1604 q1569 :); have q1610 := (fun (q1573 : q18 ≤ -(1 + 1)) => have q1607 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 1 q1578 _ q1601 q18 (@HeckeWeil.Money.payLeft 1 q826 q1597 _ q18 (@HeckeWeil.Money.payLeaf 2 1 q18))) (HeckeWeil.Money.payNeg _ _ _ _ q1606) q1573 :); have q1608 := (HeckeWeil.Money.stepTT _ _ _ q1600
       (HeckeWeil.Money.stepTL _ _ _ q1605 q1607) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1591 q1608) :) :); (HeckeWeil.Money.refuteLe _ _ q1610 :)
     have q1614 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7))) _ (@HeckeWeil.Money.payRight 35000 _ _ q87 q88 (@HeckeWeil.Money.payLeaf 25000 35000 q88))
     have q1615 := HeckeWeil.Money.payRight _ _ _ q84 _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q1614)
     have q1616 := HeckeWeil.Money.payRight _ _ _ (q134 + (q25 + q966) + q959) _ (HeckeWeil.Money.payLeft _ _ _ q126 _ q1615)
     let q1617 := q84 + (HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7)) + (q87 + HeckeWeil.Money.scale 25000 q88) + q103) + q126
     have q1618 := HeckeWeil.Money.payLeft _ _ _ q1617 _ (@HeckeWeil.Money.payLeft 35000 _ _ q959 _ (@HeckeWeil.Money.payRight 35000 _ _ q134 _ (@HeckeWeil.Money.payRight 35000 q966 q871 q25 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q957))))
     have q1623 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 1) _ (HeckeWeil.Money.payLeaf 0 1 q18)
     have q1624 := HeckeWeil.Money.payLeft _ _ _ (q161 + q1577) _ q1623
     have q1627 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payLeaf 1 1 1)
     have q1628 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1592 _ q1627)
     have q1633 := fun (q1619 : q20 = q20) (q1620 : q22 = q20) (q1621 : -1 ≤ q18) => have q1625 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q20 q1584) (HeckeWeil.Money.payNeg _ _ _ _ q1624)
       (HeckeWeil.Money.weakenEq _ _ q1619) :); have q1626 := (HeckeWeil.Money.stepLL _ _ _ q1625 (@HeckeWeil.Money.payLe 1 _ _ _ q22 q20 (@HeckeWeil.Money.payRight 1 _ _ _ q22 q1588) (@HeckeWeil.Money.payRight 1 _ q1592 _ q20
       (@HeckeWeil.Money.payLeft 1 q161 q797 q775 q20 (HeckeWeil.Money.payLeaf 0 1 q20))) (@HeckeWeil.Money.weakenEq q22 q20 q1620)) :); have q1629 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1628 (@HeckeWeil.Money.payLeft 1 _ _ q1592 q18
       (@HeckeWeil.Money.payRight 1 q169 q796 _ q18 (HeckeWeil.Money.payLeaf 0 1 q18))) q1621 :); have q1632 := (fun (q1622 : 1 < q22) => have q1630 := (HeckeWeil.Money.stepLT _ _ _ q1629 (@HeckeWeil.Money.payLt 0 _ _ _ _ q22
       (@HeckeWeil.Money.payLeft 1 _ _ q1592 _ (@HeckeWeil.Money.payLeft 1 _ _ q796 _ (HeckeWeil.Money.payLeaf 1 1 1))) (@HeckeWeil.Money.payRight 1 q1592 _ _ q22 q1603) q1622) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepLT _ _ _ q1626 q1630) :) :); (HeckeWeil.Money.refuteLt _ _ q1632 :)
     have q1637 := HeckeWeil.Money.payLeft _ _ _ q65 _ (@HeckeWeil.Money.payLeft 35000 q38 _ q522 q36 (@HeckeWeil.Money.payRight 35000 _ q542 q35 q36 (@HeckeWeil.Money.payLeft 35000 q37 q535 _ q36
       (HeckeWeil.Money.payLeaf 35000 35000 q36))))
     let q1638 := q134 + (q25 + q871)
     have q1639 := HeckeWeil.Money.payLeft _ _ _ q1617 _ (HeckeWeil.Money.payRight _ _ _ q1638 _ q1637)
     have q1640 := HeckeWeil.Money.payRight _ _ _ q521 _ (@HeckeWeil.Money.payLeft 35000 q502 _ q44 q41 (@HeckeWeil.Money.payLeaf 0 35000 q41))
     have q1641 := HeckeWeil.Money.payLeft _ _ _ q65 _ (HeckeWeil.Money.payRight _ _ _ q38 _ q1640)
     have q1642 := HeckeWeil.Money.payLeft _ _ _ q1617 _ (HeckeWeil.Money.payRight _ _ _ q1638 _ q1641)
     have q1643 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q7) q475
     let q1647 := HeckeWeil.Money.scale 1 q12
     have q1648 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q10 + q1647) _ (HeckeWeil.Money.payLeaf 0 1 τ)
     have q1649 := HeckeWeil.Money.payLeft _ _ _ q1647 _ (HeckeWeil.Money.payLeaf 0 1 q10)
     have q1650 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 τ) _ q1649
     have q1656 := fun (q1644 : q12 = q12) (q1645 : 0 < τ) => have q1651 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1648 q1650) (@HeckeWeil.Money.payRight 1 _ _ _ q12
       (@HeckeWeil.Money.payRight 1 q1647 _ _ q12 (@HeckeWeil.Money.payLeaf 1 1 q12))) (HeckeWeil.Money.flipEq _ _ q1644) :); have q1655 := (fun (q1646 : q12 < q10) => have q1652 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 1 _ _ _ q12 (@HeckeWeil.Money.payRight 1 q1647 _ _ q12 (@HeckeWeil.Money.payLeaf 1 1 q12))) q1650 q1646 :); have q1653 := (HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ τ
       (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 _ _ _ τ (HeckeWeil.Money.payLeaf 0 1 τ)) q1645) q1652 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1651 q1653) :) :); (HeckeWeil.Money.refuteLt _ _ q1655 :)
     have q1657 := HeckeWeil.Money.protectCut _ q1656 (HeckeWeil.Money.NormLemma.rr q12) ht
     have q1658 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q10) _ _ _ (HeckeWeil.Money.Bridge.right q12) q1643 q1657
     have q1659 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1639 q1642 q1658
     have q1660 := HeckeWeil.Money.payLeaf 58310000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1661 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120000 (Real.log 1)) _ q1660
     have q1662 := HeckeWeil.Money.payRight _ _ _ q25 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q1661)
     have q1663 := HeckeWeil.Money.payLeft _ _ _ q66 _ (HeckeWeil.Money.payRight _ _ _ q134 _ q1662)
     have q1664 := HeckeWeil.Money.payScale 10000 1 (q135 + q1617) (q1638 + q66 + q1617) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1617 _ q1663)
     have q1665 := HeckeWeil.Money.payRight _ _ _ q1638 _ (@HeckeWeil.Money.payLeft 10000 q46 _ q65 q39 (@HeckeWeil.Money.payRight 10000 _ _ q38 q39 (@HeckeWeil.Money.payLeft 10000 _ q521 q45 q39 q511)))
     have q1666 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1664 (HeckeWeil.Money.payLeft _ _ _ q1617 _ q1665)
     have q1667 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7))) _ (@HeckeWeil.Money.payRight 10000 _ q89 q87 q88 (@HeckeWeil.Money.payLeaf 25000 10000 q88))
     have q1668 := HeckeWeil.Money.payRight _ _ _ q84 _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q1667)
     have q1669 := HeckeWeil.Money.payRight _ _ _ q135 _ (HeckeWeil.Money.payLeft _ _ _ q126 _ q1668)
     have q1674 := fun (q1 : (¬Nat.cast n * 2 * Nat.cast k ≤ ε * Focus.r F ^ 2 / 8 * (Nat.cast j * Nat.cast d ^ 2 * Nat.cast k) :)) => have q624 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q623 q1) :);
       have q625 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q572 q624) :); have q626 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q556 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q564 q570) (HeckeWeil.Money.weakenEq _ _ q625) :);
       have q672 := (HeckeWeil.Money.protectCut _ q671 (HeckeWeil.Money.stepLT _ _ _ q572 q624) :); have q673 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q672) :); have q674 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ q569 _ q659) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q662 q666) q673 :); have q675 := (HeckeWeil.Money.stepLL _ _ _ q626 (HeckeWeil.Money.stepLL _ _ _ q657 q674) :);
       have q721 := (HeckeWeil.Money.protectCut _ q720 q672 (HeckeWeil.Money.DB.maxB q20 0) :); have q722 := (HeckeWeil.Money.DB.mulPP _ _ q721 (HeckeWeil.Money.Translate.yes _ _ q472 hj) :); have q723 := (HeckeWeil.Money.flipEq _ _
       (HeckeWeil.Money.DB.mulLogP _ _ q722) :); have q724 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payPlus 25000 _ _ _ q67 q69 (@HeckeWeil.Money.payRight 25000 _ _ q701 q67
       (@HeckeWeil.Money.payLeft 25000 _ q676 q695 q67 q665)) q702) q714 q723 :); have q725 := (HeckeWeil.Money.stepLL _ _ _ q691 (HeckeWeil.Money.stepLL _ _ _ q711 q724) :); have q732 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q728
       (HeckeWeil.Money.payRight _ _ _ q701 _ q731) (@HeckeWeil.Money.flipEq q70 _ (@HeckeWeil.Money.DB.mulLogP ε _ (@HeckeWeil.Money.DB.mulPP ε _ he q722))) :); have q743 := (HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.mulLogP _ _
       (@HeckeWeil.Money.DB.mulPP _ _ (@HeckeWeil.Money.DB.evenPos q55 2 q449) (@HeckeWeil.Money.DB.mulPP ε _ he q722))) :); have q756 := (HeckeWeil.Money.DB.mulPP _ _ q755 (@HeckeWeil.Money.DB.mulPP _ _
       (@HeckeWeil.Money.DB.evenPos q55 2 q449) (@HeckeWeil.Money.DB.mulPP ε _ he q722)) :); have q757 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q756) :); have q758 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q744
       (HeckeWeil.Money.payRight _ _ _ q748 _ q746) q757 :); have q759 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q737 q742 q743) q758 :); have q768 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q763
       (HeckeWeil.Money.payRight _ _ _ q748 _ q767) (@HeckeWeil.Money.flipEq q81 _ (@HeckeWeil.Money.DB.mulLogP _ q78 (@HeckeWeil.Money.DB.Same.pos q78 _ (HeckeWeil.Money.DB.scaleSame 0 7 q78) q756))) :);
       have q863 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q768 q846) (HeckeWeil.Money.stepTT _ _ _ q851 q862) :); have q864 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q732 q759) q863 :);
       have q865 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q675 q725) q864 :); have q913 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 25000 _ _ q905 q81 (@HeckeWeil.Money.payLeft 25000 _ _ q126 q81
       (@HeckeWeil.Money.payLeft 25000 q84 q772 _ q81 q764))) (HeckeWeil.Money.payRight _ _ _ q905 _ q912) (@HeckeWeil.Money.DB.logPosLt _ q92 (@HeckeWeil.Money.DB.Same.pos q78 _ (HeckeWeil.Money.DB.scaleSame 0 7 q78) q756) q624) :);
       have q914 := (HeckeWeil.Money.stepTT _ _ _ q899 (HeckeWeil.Money.stepLT _ _ _ q909 q913) :); have q954 := (HeckeWeil.Money.protectCut _ q952
       (HeckeWeil.Money.NormLemma.rr q6) HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper (HeckeWeil.Money.Translate.unitP _ q953 q721) :); have q955 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right
       (Nat.cast j)) _ _ _ (HeckeWeil.Money.Bridge.right q6) (HeckeWeil.Money.Translate.yes _ _ q472 hj) q954 :); have q956 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q905 _ q918) q921 q955 :);
       have q1543 := (HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.DB.Same.pos q78 _ (HeckeWeil.Money.DB.scaleSame 0 7 q78) q756) :); have q1544 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ he q722) :);
       have q1550 := (HeckeWeil.Money.protectCut _ q1542 (@HeckeWeil.Money.DB.logPosLt _ q92 (@HeckeWeil.Money.DB.Same.pos q78 _ (HeckeWeil.Money.DB.scaleSame 0 7 q78) q756) q624) q1543 (HeckeWeil.Money.DB.mulLogP _ _ q756)
       (@HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.DB.mulPP _ _ (@HeckeWeil.Money.DB.evenPos q55 2 q449) (@HeckeWeil.Money.DB.mulPP ε _ he q722))) q1544 (HeckeWeil.Money.DB.mulLogP _ _ q722) q710 (HeckeWeil.Money.DB.mulLogP _ _ q689)
       (HeckeWeil.Money.DB.mulLogP _ _ q672) (HeckeWeil.Money.DB.mulLogP _ _ q655) q625 (@HeckeWeil.Money.DB.logPosLe _ q113 (@HeckeWeil.Money.DB.Same.pos q95 _ (@HeckeWeil.Money.DB.scaleSame 99 0 q95) q500)
       (HeckeWeil.Money.Translate.yes _ _ q654 mesh)) q547 (HeckeWeil.Money.DB.mulLogP _ _ q515) (HeckeWeil.Money.DB.mulLogP _ _ q500) (HeckeWeil.Money.DB.mulLogP _ _ q449) (HeckeWeil.Money.DB.mulLogP _ _ q422)
       (HeckeWeil.Money.DB.logPosLe _ _ q388 q448) (HeckeWeil.Money.DB.mulLogP _ _ q388) q886 q380 q875 q1545 q1546 q1547 q1548 (HeckeWeil.Money.LogConst.splitLog 7 1 3 0 rfl) q1549 (HeckeWeil.Money.LogConst.ratLog 0 999999)
       (HeckeWeil.Money.LogConst.ratLog 0 7) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (HeckeWeil.Money.DB.powLog (Focus.s F) 1000) (HeckeWeil.Money.DB.powLog ε 3) (HeckeWeil.Money.DB.powLog R 2)
       (HeckeWeil.Money.DB.powLog q55 2) (Real.log_inv q47) (HeckeWeil.Money.DB.powLog (Focus.s F) 40) :); have q1557 := (HeckeWeil.Money.protectCut _ q980 q1550 (HeckeWeil.Money.protectCut _ q1556 q672 q473) :);
       have q1558 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q971 q973 q1557 :); have q1559 := (HeckeWeil.Money.stepTT _ _ _ q956 (HeckeWeil.Money.stepLT _ _ _ q964 q1558) :); have q1612 := (HeckeWeil.Money.protectCut _ q1611
       (HeckeWeil.Money.DB.maxL _ _ q844) q1557 (HeckeWeil.Money.NormLemma.rr q20) (HeckeWeil.Money.DB.floorB q17) (HeckeWeil.Money.NormLemma.rr q17) :); have q1613 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payNeg _ _ _ _ q1561) (HeckeWeil.Money.payLeft _ _ _ q969 _ q1562) (HeckeWeil.Money.protectCut _ q1567 q1612) :); have q1634 := (HeckeWeil.Money.protectCut _ q1633 (HeckeWeil.Money.NormLemma.rr q20)
       (HeckeWeil.Money.DB.maxL _ _ q844) (HeckeWeil.Money.protectCut _ q1567 q1612) :); have q1635 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q22) _ _ _ (HeckeWeil.Money.Bridge.right 1)
       (HeckeWeil.Money.protectCut _ q1556 q672 q473) q1634 :); have q1636 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1616 q1618 q1635 :); have q1670 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1666 q1669 q1550 :);
       have q1671 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1613 q1636) (HeckeWeil.Money.stepLT _ _ _ q1659 q1670) :); have q1672 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q896 q914)
       (HeckeWeil.Money.stepTT _ _ _ q1559 q1671) :); have q1673 := (HeckeWeil.Money.stepLT _ _ _ q551 (HeckeWeil.Money.stepTT _ _ _ q865 q1672) :); (HeckeWeil.Money.crash _ q1673 :)
     exact byContradiction q1674)
  · (set_option backward.isDefEq.respectTransparency false in
     let q1 : ℝ := Nat.cast j * Nat.cast d ^ 2 * Nat.cast k
     let q2 : ℝ := Nat.cast j + Nat.cast k
     let q3 := sharp u q2
     have q4 := @congrArg _ Prop _ _ (fun _a => _a ≤ Real.exp (-τ)) (@Focus.error.eq_1 E F m j k n q1 q3)
     let q5 := Focus.cost F m
     let q6 := q1 ^ 2
     let q7 := Focus.inner F * Focus.outer F
     let q8 := q7 ^ n
     let q9 := q5 ^ (j + k + j)
     let q10 := q6 * q8 * q9 * q3
     have q11 := (by ring : (q1 * (q1 * (Focus.inner F ^ n * q5 ^ j * q5 ^ k * q3) * (Focus.outer F ^ n * q5 ^ j * 1)) = q10 :))
     have q12 := @congrArg _ Prop _ _ (fun _a => _a ≤ Real.exp (-τ)) q11
     let q14 : ℝ := Nat.cast (Param.r u)
     let q15 := Real.log q14
     let q16 := q15 * q2
     let q17 := HeckeWeil.Money.scale 300000000000000000000000000000000 q16
     let q18 := HeckeWeil.Money.NormLemma.qp 99 0 * q16
     let q19 := HeckeWeil.Money.scale 3000000000000000000000000000000 q18
     let q20 := q17 + q19
     have q21 := HeckeWeil.Money.payLeaf 3000000000000000000000000000000 1000000000 τ
     have q22 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1000000000 (-τ)) _ q21
     let q23 := HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0 * q16
     let q24 := HeckeWeil.Money.scale 3000000000 q23
     have q25 := HeckeWeil.Money.payRight _ _ _ q20 _ (HeckeWeil.Money.payRight _ _ _ q24 _ q22)
     let q26 := τ + q18
     let q27 := HeckeWeil.Money.scale 3000000000000000000000000000000 q26
     let q28 := HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0 * q26
     let q29 := q27 + HeckeWeil.Money.scale 3 q28
     let q30 := -q28
     let q31 : ℝ := Int.cast ⌊q30⌋
     let q32 := -q31
     let q33 := HeckeWeil.Money.scale 3 q30 + (HeckeWeil.Money.scale 3 q31 + HeckeWeil.Money.scale 3 q32)
     let q34 := q29 + q33
     let q35 := max q32 0
     let q36 := -q35
     let q37 := HeckeWeil.Money.scale 1000000000 q36
     let q38 := HeckeWeil.Money.scale 1000000000 q35 + q37
     let q39 := Real.exp q23
     let q40 := Real.log q39
     let q41 := q1 ^ 2
     let q42 := Real.log q41
     let q43 := HeckeWeil.Money.scale 1000000000 q42
     let q44 := HeckeWeil.Money.scale 3000000000 q40 + q43
     let q45 := q38 + (HeckeWeil.Money.scale 1000000000 (Real.log (Real.exp (-τ))) + q44)
     let q46 := q8 * q41
     let q47 := HeckeWeil.Money.scale 1000000000 (Real.log q46)
     let q48 := q9 * q46
     let q49 := HeckeWeil.Money.scale 1000000000 (Real.log q48)
     let q50 := q47 + (HeckeWeil.Money.scale 1000000000 (Real.log q8) + q49)
     let q51 := Real.log q9
     let q52 := HeckeWeil.Money.scale 1000000000 q51
     let q53 := q39 * q48
     let q54 := Real.log q53
     let q55 := HeckeWeil.Money.scale 1000000000 q54
     let q56 := Real.log (Real.exp q36)
     let q57 := q50 + (q52 + (q55 + HeckeWeil.Money.scale 1000000000 q56))
     let q58 := q45 + q57
     have q59 := HeckeWeil.Money.payLeft _ _ _ q58 _ (HeckeWeil.Money.payLeft _ _ _ q34 _ q25)
     have q60 := HeckeWeil.Money.payLeaf 1000000000 1000000000 (-τ)
     have q61 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3000000000000000000001000000000 τ) _ q60
     have q62 := HeckeWeil.Money.payRight _ _ _ q20 _ (HeckeWeil.Money.payRight _ _ _ q24 _ q61)
     have q63 := HeckeWeil.Money.payLeft _ _ _ q58 _ (HeckeWeil.Money.payLeft _ _ _ q34 _ q62)
     have q64 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr (-τ))
     have q65 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q59) q63 q64
     have q66 := HeckeWeil.Money.payLeaf 1000000000 1000000000 (Real.log (Real.exp (-τ)))
     have q67 := HeckeWeil.Money.payRight _ _ _ q38 _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q66)
     let q68 := HeckeWeil.Money.scale 3000000000000000000001000000000 τ + HeckeWeil.Money.scale 1000000000 (-τ)
     let q69 := q24 + q68
     let q70 := q20 + q69 + q34
     have q71 := HeckeWeil.Money.payRight _ _ _ q70 _ (HeckeWeil.Money.payLeft _ _ _ q57 _ q67)
     have q72 := HeckeWeil.Money.payLe _ _ _ _ _ _ q63 q71 (HeckeWeil.Money.flipEq _ _ (Real.log_exp (-τ)))
     have q73 := HeckeWeil.Money.payLeft _ _ _ q34 _ (@HeckeWeil.Money.payRight 3000000000 _ q69 q20 q23 (@HeckeWeil.Money.payLeft 3000000000 _ q24 q68 q23 (@HeckeWeil.Money.payLeaf 0 3000000000 q23)))
     let q74 := HeckeWeil.Money.scale 2000000000 (Real.log (Real.exp (-τ)))
     let q75 := q38 + (q74 + q44) + q57
     let q76 := HeckeWeil.Money.scale 0 q23 + q68
     let q77 := q20 + q76 + q34 + q75
     have q78 := HeckeWeil.Money.payScale 3000000000 1 q77 (q70 + q75) q23 (HeckeWeil.Money.payLeft _ _ _ q75 _ q73)
     have q79 := HeckeWeil.Money.payLeft _ _ _ q34 _ (@HeckeWeil.Money.payLeft 300000000000000000000000000000000 q20 _ q76 q16 (@HeckeWeil.Money.payLeft 300000000000000000000000000000000 q17 _ q19 q16
       (@HeckeWeil.Money.payLeaf 300000000000000000000000000000000 300000000000000000000000000000000 q16)))
     let q80 := HeckeWeil.Money.scale 600000000000000000000000000000000 q16 + q19
     let q81 := q80 + q76 + q34
     have q82 := HeckeWeil.Money.payScale 3000000000 100000000000000000000000 q77 (q81 + q75) q16 (HeckeWeil.Money.payLeft _ _ _ q75 _ q79)
     have q83 := HeckeWeil.Money.payLe _ _ _ _ _ _ q78 q82 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.mulScale 99999999999999999999999 0 q16))
     have q84 := HeckeWeil.Money.payRight _ _ _ q38 _ (@HeckeWeil.Money.payRight 3000000000 _ q44 q74 q40 (@HeckeWeil.Money.payLeft 3000000000 _ _ q43 q40 (@HeckeWeil.Money.payLeaf 0 3000000000 q40)))
     have q85 := HeckeWeil.Money.payRight _ _ _ q81 _ (HeckeWeil.Money.payLeft _ _ _ q57 _ q84)
     have q86 := HeckeWeil.Money.payRight _ _ _ q80 _ (@HeckeWeil.Money.payLeft 3000000000 _ q24 q68 q23 (@HeckeWeil.Money.payLeaf 0 3000000000 q23))
     let q87 := q74 + (HeckeWeil.Money.scale 0 q40 + q43)
     let q88 := q38 + q87 + q57
     have q89 := HeckeWeil.Money.payLeft _ _ _ q88 _ (HeckeWeil.Money.payLeft _ _ _ q34 _ q86)
     have q90 := HeckeWeil.Money.payLe _ _ _ _ _ _ q85 q89 (HeckeWeil.Money.weakenEq _ _ (Real.log_exp q23))
     have q91 := HeckeWeil.Money.payLeft _ _ _ q69 _ (@HeckeWeil.Money.payLeft 300000000000000000000000000000000 q17 _ q19 q16 (@HeckeWeil.Money.payLeaf 300000000000000000000000000000000 300000000000000000000000000000000 q16))
     have q92 := HeckeWeil.Money.payLeft _ _ _ q88 _ (HeckeWeil.Money.payLeft _ _ _ q34 _ q91)
     let q93 := q70 + q88
     have q94 := HeckeWeil.Money.payScale 3000000000000000000000000000000 100 q93 (q80 + q69 + q34 + q88) q16 q92
     have q95 := HeckeWeil.Money.payLeft _ _ _ q34 _ (@HeckeWeil.Money.payLeft 3000000000000000000000000000000 q20 _ q69 q18 (@HeckeWeil.Money.payRight 3000000000000000000000000000000 q19 _ q17 q18
       (@HeckeWeil.Money.payLeaf 3000000000000000000000000000000 3000000000000000000000000000000 q18)))
     have q96 := HeckeWeil.Money.payScale 3000000000000000000000000000000 1 q93 (q17 + HeckeWeil.Money.scale 6000000000000000000000000000000 q18 + q69 + q34 + q88) q18 (HeckeWeil.Money.payLeft _ _ _ q88 _ q95)
     have q97 := HeckeWeil.Money.payLe _ _ _ _ _ _ q94 q96 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.mulScale 99 0 q16))
     have q98 := HeckeWeil.Money.stepLL _ _ _ q83 (HeckeWeil.Money.stepLL _ _ _ q90 q97)
     have q99 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q65 q72) q98
     have q100 := HeckeWeil.Money.payRight _ _ _ q20 _ (@HeckeWeil.Money.payRight 3000000000000000000000000000000 _ q68 q24 τ (@HeckeWeil.Money.payLeft 3000000000000000000000000000000 _ _ _ τ
       (@HeckeWeil.Money.payLeaf 1000000000 3000000000000000000000000000000 τ)))
     have q101 := HeckeWeil.Money.payLeft _ _ _ q88 _ (HeckeWeil.Money.payLeft _ _ _ q34 _ q100)
     have q102 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q101 (HeckeWeil.Money.payLeft _ _ _ q88 _ q95)
     let q103 := q20 + (q24 + (HeckeWeil.Money.scale 1000000000 τ + HeckeWeil.Money.scale 1000000000 (-τ)))
     have q104 := HeckeWeil.Money.payRight _ _ _ q103 _ (@HeckeWeil.Money.payLeft 3000000000000000000000000000000 q29 _ q33 q26 (@HeckeWeil.Money.payLeft 3000000000000000000000000000000 q27 _ _ q26
       (@HeckeWeil.Money.payLeaf 3000000000000000000000000000000 3000000000000000000000000000000 q26)))
     have q105 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q26)
     have q106 := HeckeWeil.Money.payLe _ _ _ _ _ _ q102 (HeckeWeil.Money.payLeft _ _ _ q88 _ q104) q105
     have q107 := HeckeWeil.Money.payRight _ _ _ q103 _ (@HeckeWeil.Money.payLeft 3 q29 _ q33 q28 (@HeckeWeil.Money.payRight 3 _ _ q27 q28 (@HeckeWeil.Money.payLeaf 3 3 q28)))
     let q108 := q103 + q34
     have q109 := HeckeWeil.Money.payScale 3 1 (q108 + q88) (q103 + (q27 + HeckeWeil.Money.scale 6 q28 + q33) + q88) q28 (HeckeWeil.Money.payLeft _ _ _ q88 _ q107)
     have q110 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3 1000000000000000000000000000000 _ _ q26 (HeckeWeil.Money.payLeft _ _ _ q88 _ q104)) q109 (@HeckeWeil.Money.flipEq _ _
       (@HeckeWeil.Money.DB.mulScale 999999999999999999999999999999 0 q26))
     have q111 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3 q31 + HeckeWeil.Money.scale 3 q32) _ (HeckeWeil.Money.payLeaf 0 3 q30)
     have q112 := HeckeWeil.Money.payRight _ _ _ (q27 + HeckeWeil.Money.scale 6 q28) _ q111
     have q113 := HeckeWeil.Money.payLeft _ _ _ q88 _ (HeckeWeil.Money.payRight _ _ _ q103 _ q112)
     have q114 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q30 + (HeckeWeil.Money.scale 3 q31 + HeckeWeil.Money.scale 3 q32)) _ (@HeckeWeil.Money.payRight 3 _ _ q27 q28 (@HeckeWeil.Money.payLeaf 3 3 q28))
     have q115 := HeckeWeil.Money.payLeft _ _ _ q88 _ (HeckeWeil.Money.payRight _ _ _ q103 _ q114)
     have q116 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q30)
     have q117 := HeckeWeil.Money.payLe _ _ _ _ _ _ q113 (HeckeWeil.Money.payNeg _ _ _ _ q115) q116
     have q118 := HeckeWeil.Money.stepLL _ _ _ q106 (HeckeWeil.Money.stepLL _ _ _ q110 q117)
     have q119 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3 q32) _ (HeckeWeil.Money.payLeaf 3 3 q31)
     have q120 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q30) _ q119
     have q121 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q29 _ q120)
     have q122 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q88 _ q121)
     have q123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6 q31) _ (HeckeWeil.Money.payLeaf 3 3 q32)
     have q124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q30) _ q123
     have q125 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q29 _ q124)
     have q126 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q32)
     have q127 := HeckeWeil.Money.payLe _ _ _ _ _ _ q122 (HeckeWeil.Money.payLeft _ _ _ q88 _ q125) q126
     have q128 := HeckeWeil.Money.payLeft _ _ _ q57 _ (@HeckeWeil.Money.payLeft 1000000000 _ q38 q87 q36 (@HeckeWeil.Money.payRight 1000000000 _ q37 _ q36 (@HeckeWeil.Money.payLeaf 0 1000000000 q36)))
     let q129 := q103 + (q29 + (HeckeWeil.Money.scale 0 q30 + (HeckeWeil.Money.scale 6 q31 + HeckeWeil.Money.scale 6 q32)))
     have q130 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q36) _ (HeckeWeil.Money.payLeaf 0 1000000000 q35)
     have q131 := HeckeWeil.Money.payLeft _ _ _ q57 _ (HeckeWeil.Money.payLeft _ _ _ q87 _ q130)
     have q132 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q129 _ q131)
     have q133 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q36)
     have q134 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q129 _ q128) q132 q133
     have q135 := HeckeWeil.Money.payRight _ _ _ q50 _ (@HeckeWeil.Money.payRight 1000000000 _ _ q52 q56 (@HeckeWeil.Money.payRight 1000000000 _ _ q55 q56 (@HeckeWeil.Money.payLeaf 0 1000000000 q56)))
     let q136 := HeckeWeil.Money.scale 0 q35
     have q137 := HeckeWeil.Money.payRight _ _ _ (q136 + HeckeWeil.Money.scale 0 q36 + q87) _ q135
     let q138 := HeckeWeil.Money.scale 0 q56
     let q139 := q52 + (q55 + q138)
     have q140 := HeckeWeil.Money.payLeft _ _ _ (q50 + q139) _ (@HeckeWeil.Money.payLeft 1000000000 _ _ q87 q36 (@HeckeWeil.Money.payRight 1000000000 _ q37 q136 q36 (@HeckeWeil.Money.payLeaf 0 1000000000 q36)))
     have q141 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q129 _ q137) (HeckeWeil.Money.payRight _ _ _ q129 _ q140) (HeckeWeil.Money.weakenEq _ _ (Real.log_exp q36))
     have q142 := HeckeWeil.Money.stepLL _ _ _ q127 (HeckeWeil.Money.stepLL _ _ _ q134 q141)
     have q143 := HeckeWeil.Money.stepLL _ _ _ q99 (HeckeWeil.Money.stepLL _ _ _ q118 q142)
     have q144 := HeckeWeil.Money.payRight _ _ _ q50 _ (@HeckeWeil.Money.payRight 1000000000 _ _ q52 q54 (@HeckeWeil.Money.payLeft 1000000000 _ q55 q138 q54 (@HeckeWeil.Money.payLeaf 0 1000000000 q54)))
     let q145 := q136 + q37
     have q146 := HeckeWeil.Money.payRight _ _ _ (q145 + q87) _ q144
     have q147 := HeckeWeil.Money.payRight _ _ _ q145 _ (@HeckeWeil.Money.payRight 1000000000 _ _ q74 q40 (@HeckeWeil.Money.payLeft 1000000000 _ _ q43 q40 (@HeckeWeil.Money.payLeaf 0 1000000000 q40)))
     let q148 := HeckeWeil.Money.scale 0 q54 + q138
     let q149 := q52 + q148
     have q150 := HeckeWeil.Money.payLeft _ _ _ (q50 + q149) _ q147
     have q151 := HeckeWeil.Money.payLeaf 1000000000 1000000000 (Real.log q48)
     have q152 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1000000000 (Real.log q8)) _ q151
     have q153 := HeckeWeil.Money.payLeft _ _ _ q149 _ (HeckeWeil.Money.payRight _ _ _ q47 _ q152)
     let q154 := HeckeWeil.Money.scale 1000000000 q40
     let q155 := q145 + (q74 + (q154 + q43))
     have q156 := HeckeWeil.Money.payRight _ _ _ q129 _ (HeckeWeil.Money.payRight _ _ _ q155 _ q153)
     have q157 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q129 _ q150) q156
     have q158 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q1 2) (@HeckeWeil.Money.NormLemma.tr _ _ q41 (@HeckeWeil.Money.NormLemma.co₂ _ q1 q1 _ _ (@HeckeWeil.Money.NormLemma.rr q1)
       (@HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat q1 1))
     have q159 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q158 (HeckeWeil.Money.NormLemma.rr q8)
     have q160 := HeckeWeil.Money.NormLemma.tr _ _ _ q159 (HeckeWeil.Money.NormLemma.ticomm q41 q8)
     have q161 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q160 (HeckeWeil.Money.NormLemma.rr q9)
     have q162 := HeckeWeil.Money.NormLemma.tr _ _ _ q161 (HeckeWeil.Money.NormLemma.ticomm q46 q9)
     have q163 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q164 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 20)
     have q165 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 20
     have q166 := HeckeWeil.Money.NormLemma.qp_pow 9 0 21 999999999999999999999 0 rfl
     have q167 := HeckeWeil.Money.NormLemma.tr _ _ _ q164 (HeckeWeil.Money.NormLemma.tr _ _ _ q165 q166)
     have q168 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 21) q167
     have q169 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q168
     have q170 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)
     have q171 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 21) (HeckeWeil.Money.NormLemma.tr _ _ _ q169 q170)
     have q172 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q171 (HeckeWeil.Money.NormLemma.rr q2)
     have q173 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q15) (HeckeWeil.Money.NormLemma.qp_nat 99)
     have q174 := HeckeWeil.Money.NormLemma.ticomm q15 (HeckeWeil.Money.NormLemma.qp 99 0)
     have q175 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q172 (HeckeWeil.Money.NormLemma.tr _ _ _ q173 q174)
     let q176 := HeckeWeil.Money.NormLemma.qp 99 0 * q15
     have q177 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0) q2 q176
     have q178 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q18 (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.tr _ _ q18 (@HeckeWeil.Money.NormLemma.ticomm q2 q176)
       (@HeckeWeil.Money.NormLemma.tiass _ q15 q2))) (@HeckeWeil.Money.NormLemma.tr _ _ q23 (@HeckeWeil.Money.NormLemma.tiass' _ _ q16) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q16 q16
       (@HeckeWeil.Money.NormLemma.qp_mul 999999999999999999999 0 99 0 99999999999999999999999 0 rfl) (@HeckeWeil.Money.NormLemma.rr q16)))
     have q179 := HeckeWeil.Money.NormLemma.tr _ _ _ q175 (HeckeWeil.Money.NormLemma.tr _ _ _ q177 q178)
     have q180 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q162 (HeckeWeil.Money.NormLemma.co Real.exp _ _ q179)
     have q181 := HeckeWeil.Money.NormLemma.tr _ _ _ q180 (HeckeWeil.Money.NormLemma.ticomm q48 q39)
     have q182 := HeckeWeil.Money.Translate.r_le q10 _ _ _ q181 (HeckeWeil.Money.NormLemma.rr (Real.exp (-τ)))
     have q187 := HeckeWeil.Money.payRight _ _ _ q155 _ (@HeckeWeil.Money.payRight 1000000000 q149 _ q50 q51 (@HeckeWeil.Money.payLeft 1000000000 q52 _ q148 q51 (@HeckeWeil.Money.payLeaf 1000000000 1000000000 q51)))
     let q188 := HeckeWeil.Money.scale 2000000000 q51 + q148
     have q189 := HeckeWeil.Money.payLeaf 1000000000 1000000000 (Real.log q46)
     have q190 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1000000000 (Real.log q8) + q49) _ q189
     have q191 := HeckeWeil.Money.payRight _ _ _ q155 _ (HeckeWeil.Money.payLeft _ _ _ q188 _ q190)
     have q192 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q129 _ q187) (HeckeWeil.Money.payRight _ _ _ q129 _ q191)
     have q198 := fun (q193 : 0 < q53) (q194 : 0 ≤ q39) => have q197 := (fun (q195 : q48 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q194 q195) q193 :); (HeckeWeil.Money.refuteLe _ _ q197 :)
     have q202 := HeckeWeil.Money.payLeaf 1000000000 1000000000 (Real.log q8)
     have q203 := HeckeWeil.Money.payRight _ _ _ q47 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q202)
     have q204 := HeckeWeil.Money.payRight _ _ _ q155 _ (HeckeWeil.Money.payLeft _ _ _ q188 _ q203)
     have q205 := HeckeWeil.Money.payRight _ _ _ q145 _ (@HeckeWeil.Money.payRight 1000000000 _ _ q74 q42 (@HeckeWeil.Money.payRight 1000000000 q43 _ q154 q42 (@HeckeWeil.Money.payLeaf 1000000000 1000000000 q42)))
     let q206 := q47 + (HeckeWeil.Money.scale 2000000000 (Real.log q8) + q49)
     let q207 := q206 + q188
     have q208 := HeckeWeil.Money.payRight _ _ _ q129 _ (HeckeWeil.Money.payLeft _ _ _ q207 _ q205)
     have q209 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q129 _ q204) q208
     have q215 := fun (q210 : 0 < q48) (q211 : 0 ≤ q9) => have q214 := (fun (q212 : q46 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q211 q212) q210 :); (HeckeWeil.Money.refuteLe _ _ q214 :)
     have q216 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
     let q219 := Focus.s F ^ 40
     let q220 := q219⁻¹
     let q221 := q220 * F.b
     have q226 := fun (q218 : q221 < 0) (q222 : 0 ≤ q220) => have q225 := (fun (q223 : 0 ≤ F.b) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q222 q223) q218 :); (HeckeWeil.Money.refuteLe _ _ q225 :)
     let q228 := q221⁻¹
     have q232 := fun (q227 : q228 < 0) => have q231 := (fun (q229 : 0 ≤ q221) => have q230 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q221) q229 :); (HeckeWeil.Money.absurdLe _ _ q230 q227 :) :);
       (HeckeWeil.Money.refuteLe _ _ q231 :)
     let q234 := Focus.s F ^ 14
     let q235 := q228 * q234
     have q240 := fun (q233 : q235 < 0) (q236 : 0 ≤ q234) => have q239 := (fun (q237 : 0 ≤ q228) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q237 q236) q233 :); (HeckeWeil.Money.refuteLe _ _ q239 :)
     let q242 := Nat.cast m * q235
     have q247 := fun (q241 : q242 < 0) (q243 : @LE.le ℝ _ 0 (Nat.cast m)) => have q246 := (fun (q244 : 0 ≤ q235) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q243 q244) q241 :); (HeckeWeil.Money.refuteLe _ _ q246 :)
     have q248 := HeckeWeil.Money.Translate.rdiv (Focus.s F ^ 14 :) (Focus.r F)
     have q249 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Focus.s F)) (HeckeWeil.Money.NormLemma.qp_nat 13)
     have q250 := HeckeWeil.Money.NormLemma.tr _ _ _ q249 (HeckeWeil.Money.NormLemma.rpnat (Focus.s F) 13)
     have q251 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Focus.s F) 14) q250
     have q252 := HeckeWeil.Money.Translate.rdiv F.b (Focus.s F ^ 40 :)
     have q253 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Focus.s F)) (HeckeWeil.Money.NormLemma.qp_nat 39)
     have q254 := HeckeWeil.Money.NormLemma.tr _ _ _ q253 (HeckeWeil.Money.NormLemma.rpnat (Focus.s F) 39)
     have q255 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Focus.s F) 40) q254
     have q256 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr F.b) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q255)
     have q257 := HeckeWeil.Money.NormLemma.tr _ _ _ q256 (HeckeWeil.Money.NormLemma.ticomm F.b q220)
     have q258 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q252 q257)
     have q259 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q251 q258
     have q260 := HeckeWeil.Money.NormLemma.tr _ _ _ q259 (HeckeWeil.Money.NormLemma.ticomm q234 q228)
     have q261 := HeckeWeil.Money.NormLemma.tr _ (Focus.s F ^ 14 * (F.b / Focus.s F ^ 40)⁻¹ :) _ q248 q260
     have q262 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q261 (HeckeWeil.Money.NormLemma.rr (Nat.cast m))
     have q263 := HeckeWeil.Money.NormLemma.ticomm q235 (Nat.cast m)
     have q264 := HeckeWeil.Money.Translate.r_le _ q5 _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q262 q263)
     have q266 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast m))
     have q268 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q219) (HeckeWeil.Money.DB.evenNN (Focus.s F) 20)
     let q270 := ε * R
     have q271 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 999999 q270) (HeckeWeil.Money.DB.mulPP _ _ he hR')
     have q272 := (by ring : (q270 / 10 ^ 6 = q270 * (10 ^ 6)⁻¹ :))
     have q273 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
     have q274 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
     have q275 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
     have q276 := HeckeWeil.Money.NormLemma.tr _ _ _ q273 (HeckeWeil.Money.NormLemma.tr _ _ _ q274 q275)
     have q277 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q276
     have q278 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q277) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
     have q279 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q270) q278
     have q280 := HeckeWeil.Money.NormLemma.ticomm q270 (HeckeWeil.Money.NormLemma.qp 0 999999)
     have q281 := HeckeWeil.Money.NormLemma.tr _ _ _ q272 (HeckeWeil.Money.NormLemma.tr _ _ _ q279 q280)
     have q282 := HeckeWeil.Money.Translate.r_eq _ (buffer ε R) _ _ (HeckeWeil.Money.NormLemma.rr F.b) q281
     have q283 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q282 hb)
     have q284 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.stepTL _ _ _ q271 q283)
     have q285 := fun (q217 : ¬0 ≤ q5) => have q265 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q264 q217) :); have q267 := (HeckeWeil.Money.protectCut _ q240 (HeckeWeil.Money.protectCut _ q247 q265 q266)
       (HeckeWeil.Money.DB.evenNN (Focus.s F) 7) :); have q269 := (HeckeWeil.Money.protectCut _ q226 (HeckeWeil.Money.protectCut _ q232 q267) q268 :); (HeckeWeil.Money.badPair _ _ q269 q284 :)
     let q287 := Real.exp (OfScientific.ofScientific 1 false 20 * Param.L u)
     let q288 := HeckeWeil.Money.NormLemma.qp 99999999999999999999 0 * q15
     let q289 := HeckeWeil.Money.scale 3549184000 q288
     let q290 := q289 + (HeckeWeil.Money.scale 1756846079999808344064
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927449281587017
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q291 := HeckeWeil.Money.payLeaf 0 35491840000000000000000000000000 q15
     let q292 := HeckeWeil.Money.NormLemma.qp 9999999999999999999999 0 * q15
     let q293 := HeckeWeil.Money.scale 3549184000 q292
     have q294 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17568460799998083440640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _
       (HeckeWeil.Money.payLeft _ _ _ q293 _ q291)
     let q295 := Real.log q15
     let q296 := HeckeWeil.Money.scale 1756846080000000000000 q295
     let q297 := Real.log (Real.exp q292)
     let q298 := HeckeWeil.Money.scale 3549184000 q297
     let q299 := HeckeWeil.Money.scale 3549184000 (Real.log q219)
     let q300 := Real.log (Focus.s F)
     let q301 := q299 + HeckeWeil.Money.scale 191655936000 q300
     let q302 := Real.log q220
     let q303 := HeckeWeil.Money.scale 3549184000 (Real.log q221)
     let q304 := HeckeWeil.Money.scale 3549184000 q302 + q303
     let q305 := q301 + q304
     let q306 := HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000014307401047428178138953 (Real.log 1) + (q296 + q298) + q305
     have q307 := HeckeWeil.Money.payLeft _ _ _ q306 _ (HeckeWeil.Money.payLeft _ _ _ q290 _ q294)
     let q308 := HeckeWeil.Money.scale 3549184000 (Real.log F.b)
     let q309 := Real.log q228
     let q310 := HeckeWeil.Money.scale 3549184000 q309 + HeckeWeil.Money.scale 3549184000 (Real.log q234)
     let q311 := q308 + q310
     let q312 := Real.log q235
     let q313 := HeckeWeil.Money.scale 3549184000 q312
     let q314 := Real.log q242
     let q315 := HeckeWeil.Money.scale 3549184000 q314
     let q316 := q313 + (q315 + HeckeWeil.Money.scale 3549184000 (Real.log (Nat.cast m)))
     let q317 := q311 + q316
     let q318 : ℝ := Nat.cast d ^ 2
     let q319 := Real.log q318
     let q320 := Real.log (Nat.cast d)
     let q321 := q318 * Nat.cast j
     let q322 := HeckeWeil.Money.scale 878423040000000000000 (Real.log q321)
     let q323 := HeckeWeil.Money.scale 1756846080000000000000 q320 + q322
     let q324 := Real.log (Nat.cast j)
     let q325 := q2 * q15
     let q326 := Real.log q325
     let q327 := HeckeWeil.Money.scale 878423040000000000000 q326
     let q328 := HeckeWeil.Money.scale 878423040000000000000 q324 + q327
     let q329 := Real.log q2
     let q330 := HeckeWeil.Money.scale 878423040000000000000 q329
     let q331 := HeckeWeil.Money.NormLemma.qp 99 0 * q325
     let q332 := Real.log q331
     let q333 := HeckeWeil.Money.scale 878423040000000000000 q332
     let q334 := q328 + (q330 + q333)
     let q335 := HeckeWeil.Money.scale 878423040000000000000 q319 + q323 + q334
     let q336 := q317 + q335
     let q337 := τ + q331
     let q338 := q337 * q15
     let q339 := Real.log q338
     let q340 := HeckeWeil.Money.scale 878423040000000000000 q339
     let q341 := Real.log q337
     let q342 := q340 + HeckeWeil.Money.scale 878423040000000000000 q341
     let q343 := HeckeWeil.Money.scale 1756846080000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q342
     let q344 := Real.log (HeckeWeil.Money.NormLemma.qp 99 0 * q338)
     let q345 := HeckeWeil.Money.scale 878423040000000000000 q344
     let q346 := R ^ 2
     let q347 := HeckeWeil.Money.scale 878423040000000000000 (Real.log q346) + HeckeWeil.Money.scale 1756846080000000000000 (Real.log R)
     let q348 := q345 + q347
     let q349 := ε ^ 3
     let q350 := q349 * q321
     let q351 := HeckeWeil.Money.scale 878423040000000000000 (Real.log q350)
     let q352 := HeckeWeil.Money.scale 2635269120000000000000 (Real.log ε) + q351
     let q353 := HeckeWeil.Money.scale 878423040000000000000 (Real.log q349) + q352
     let q354 := q346 * q350
     let q355 := Real.log q354
     let q356 := HeckeWeil.Money.scale 878423040000000000000 q355
     let q357 := q356 + HeckeWeil.Money.scale 3549184000 (Real.log q270)
     let q358 := HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999 * q270))
     let q359 := q358 + HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
     let q360 := q357 + q359
     let q361 := q353 + q360
     let q362 := q343 + q348 + q361
     let q363 := Focus.s F ^ 1000
     let q364 := HeckeWeil.Money.scale 191655936 (Real.log q176)
     let q365 := Real.log (Real.exp q288)
     let q366 := HeckeWeil.Money.scale 3549184000 q365
     let q367 := q364 + q366
     let q368 : ℝ := Nat.cast u.t
     let q369 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q368
     let q370 := Real.log q369
     let q371 := Real.log q368
     let q372 := HeckeWeil.Money.scale 1756846079999808344064 q370 + HeckeWeil.Money.scale 1756846079999808344064 q371
     let q373 := HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927427986483017 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q372
     let q374 := q14 ^ 20000000000
     let q375 := Real.log q374
     let q376 := HeckeWeil.Money.scale 1756846080000000000000 q375 + (HeckeWeil.Money.scale 1756846079999808344064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 3549184000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999 0))) + (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q377 := HeckeWeil.Money.scale 191655936 (Real.log q363) + q367 + q373 + q376
     let q378 := q362 + q377
     have q379 := HeckeWeil.Money.payLeft _ _ _ q378 _ (HeckeWeil.Money.payLeft _ _ _ q336 _ q307)
     let q380 := HeckeWeil.Money.scale 17568460799998083440640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 0 q15 + q293)
     let q381 := q380 + q290
     let q382 := q381 + q306 + q336 + q378
     let q383 := HeckeWeil.Money.scale 35491840000000000000000000000000 q15 + q293
     let q384 := HeckeWeil.Money.scale 17568460799998083440640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + q383
     let q385 := q384 + q290
     let q386 := q385 + q306
     let q387 := q386 + q336
     have q388 := HeckeWeil.Money.payScale 3549184000 10000000000000000000000 q382 (q387 + q378) q15 q379
     have q389 := HeckeWeil.Money.payLeaf 3549184000 3549184000 q292
     have q390 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q15) _ q389
     have q391 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17568460799998083440640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ q390
     have q392 := HeckeWeil.Money.payLeft _ _ _ q306 _ (HeckeWeil.Money.payLeft _ _ _ q290 _ q391)
     have q393 := HeckeWeil.Money.payLeft _ _ _ q378 _ (HeckeWeil.Money.payLeft _ _ _ q336 _ q392)
     have q394 := HeckeWeil.Money.payScale 3549184000 1 q382
       (HeckeWeil.Money.scale 17568460799998083440640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 0 q15 + HeckeWeil.Money.scale 7098368000 q292) + q290 + q306 + q336 + q378) q292 q393
     have q395 := HeckeWeil.Money.payLe _ _ _ _ _ _ q388 q394 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.mulScale 9999999999999999999999 0 q15))
     have q396 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000014307401047428178138953 (Real.log 1)) _
       (@HeckeWeil.Money.payRight 3549184000 q298 _ q296 q297 (@HeckeWeil.Money.payLeaf 3549184000 3549184000 q297))
     have q397 := HeckeWeil.Money.payRight _ _ _ q381 _ (HeckeWeil.Money.payLeft _ _ _ q305 _ q396)
     have q398 := HeckeWeil.Money.payLeft _ _ _ q378 _ (HeckeWeil.Money.payLeft _ _ _ q336 _ q397)
     have q399 := HeckeWeil.Money.payLe _ _ _ _ _ _ q393 q398 (HeckeWeil.Money.flipEq _ _ (Real.log_exp q292))
     let q400 := HeckeWeil.Money.scale 7098368000 q297
     let q401 := q296 + q400
     let q402 := HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000014307401047428178138953 (Real.log 1) + q401
     have q403 := HeckeWeil.Money.payRight _ _ _ q402 _ (@HeckeWeil.Money.payLeft 3549184000 _ q301 q304 _ (@HeckeWeil.Money.payLeft 3549184000 _ q299 _ _ (@HeckeWeil.Money.payLeaf 0 3549184000 _)))
     have q404 := HeckeWeil.Money.payLeft _ _ _ q336 _ (HeckeWeil.Money.payRight _ _ _ q381 _ q403)
     have q405 := HeckeWeil.Money.payLeaf 191655936000 141967360000 q300
     have q406 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log q219)) _ q405
     have q407 := HeckeWeil.Money.payRight _ _ _ q402 _ (HeckeWeil.Money.payLeft _ _ _ q304 _ q406)
     have q408 := HeckeWeil.Money.payLeft _ _ _ q336 _ (HeckeWeil.Money.payRight _ _ _ q381 _ q407)
     have q409 := HeckeWeil.Money.payScale 3549184000 40 (q381 + (q402 + (HeckeWeil.Money.scale 0 (Real.log q219) + HeckeWeil.Money.scale 191655936000 q300 + q304)) + q336 + q378) (q381 + (q402 + (HeckeWeil.Money.scale 0
       (Real.log q219) + HeckeWeil.Money.scale 333623296000 q300 + q304)) + q336 + q378) q300 (HeckeWeil.Money.payLeft _ _ _ q378 _ q408)
     have q410 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (Focus.s F) 40)
     have q411 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q378 _ q404) q409 q410
     have q412 := HeckeWeil.Money.stepLL _ _ _ q395 (HeckeWeil.Money.stepLL _ _ _ q399 q411)
     have q413 := HeckeWeil.Money.payLeaf 0 3549184000 (Real.log q219)
     have q414 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 333623296000 q300) _ q413
     have q415 := HeckeWeil.Money.payRight _ _ _ q402 _ (HeckeWeil.Money.payLeft _ _ _ q304 _ q414)
     have q416 := HeckeWeil.Money.payLeft _ _ _ q336 _ (HeckeWeil.Money.payRight _ _ _ q381 _ q415)
     have q417 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q378 _ q416)
     let q418 := q299 + HeckeWeil.Money.scale 333623296000 q300
     have q419 := HeckeWeil.Money.payRight _ _ _ q418 _ (@HeckeWeil.Money.payLeft 3549184000 _ _ q303 q302 (@HeckeWeil.Money.payLeaf 3549184000 3549184000 q302))
     have q420 := HeckeWeil.Money.payRight _ _ _ q381 _ (HeckeWeil.Money.payRight _ _ _ q402 _ q419)
     have q421 := HeckeWeil.Money.payLeft _ _ _ q378 _ (HeckeWeil.Money.payLeft _ _ _ q336 _ q420)
     have q422 := HeckeWeil.Money.payLe _ _ _ _ _ _ q417 q421 (HeckeWeil.Money.flipEq _ _ (Real.log_inv q219))
     have q423 := HeckeWeil.Money.payLeft _ _ _ q316 _ (@HeckeWeil.Money.payRight 3549184000 _ q310 q308 q309 (@HeckeWeil.Money.payLeft 3549184000 _ _ _ q309 (@HeckeWeil.Money.payLeaf 0 3549184000 q309)))
     have q424 := HeckeWeil.Money.payRight _ _ _ (q381 + (q402 + (q418 + (HeckeWeil.Money.scale 7098368000 q302 + q303)))) _ (HeckeWeil.Money.payLeft _ _ _ q335 _ q423)
     have q425 := HeckeWeil.Money.payLeaf 0 3549184000 (Real.log q221)
     have q426 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368000 q302) _ q425
     have q427 := HeckeWeil.Money.payRight _ _ _ q402 _ (HeckeWeil.Money.payRight _ _ _ q418 _ q426)
     let q428 := HeckeWeil.Money.scale 0 q309
     have q429 := HeckeWeil.Money.payLeft _ _ _ (q308 + (q428 + HeckeWeil.Money.scale 3549184000 (Real.log q234)) + q316 + q335) _ (HeckeWeil.Money.payRight _ _ _ q381 _ q427)
     have q430 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q378 _ q429)
     have q431 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q378 _ q424) q430 (@HeckeWeil.Money.weakenEq q309 _ (@Real.log_inv q221))
     have q432 := HeckeWeil.Money.payLeaf 0 3549184000 (Real.log q234)
     have q433 := HeckeWeil.Money.payRight _ _ _ q308 _ (HeckeWeil.Money.payRight _ _ _ q428 _ q432)
     have q434 := HeckeWeil.Money.payLeft _ _ _ q335 _ (HeckeWeil.Money.payLeft _ _ _ q316 _ q433)
     let q435 := HeckeWeil.Money.scale 7098368000 q302 + HeckeWeil.Money.scale 0 (Real.log q221)
     let q436 := q381 + (q402 + (q418 + q435))
     have q437 := HeckeWeil.Money.payLeft _ _ _ q378 _ (HeckeWeil.Money.payRight _ _ _ q436 _ q434)
     have q438 := HeckeWeil.Money.payRight _ _ _ q402 _ (@HeckeWeil.Money.payLeft 49688576000 q418 _ q435 q300 (@HeckeWeil.Money.payRight 49688576000 _ _ q299 q300 (@HeckeWeil.Money.payLeaf 333623296000 49688576000 q300)))
     let q439 := q308 + (q428 + HeckeWeil.Money.scale 0 (Real.log q234))
     let q440 := q439 + q316
     let q441 := q440 + q335
     have q442 := HeckeWeil.Money.payLeft _ _ _ q441 _ (HeckeWeil.Money.payRight _ _ _ q381 _ q438)
     let q443 := q381 + (q402 + (q299 + HeckeWeil.Money.scale 383311872000 q300 + q435))
     have q444 := HeckeWeil.Money.payScale 3549184000 14 (q436 + q441 + q378) (q443 + q441 + q378) q300 (HeckeWeil.Money.payLeft _ _ _ q378 _ q442)
     have q445 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (Focus.s F) 14)
     have q446 := HeckeWeil.Money.stepLL _ _ _ q431 (HeckeWeil.Money.payLe _ _ _ _ _ _ q437 q444 q445)
     have q447 := HeckeWeil.Money.stepLL _ _ _ q412 (HeckeWeil.Money.stepLL _ _ _ q422 q446)
     have q448 := HeckeWeil.Money.payRight _ _ _ q440 _ (@HeckeWeil.Money.payLeft 878423040000000000000 _ _ q334 q319 (@HeckeWeil.Money.payLeft 878423040000000000000 _ _ q323 q319 (@HeckeWeil.Money.payLeaf 0 878423040000000000000 q319)))
     have q449 := HeckeWeil.Money.payLeft _ _ _ q378 _ (HeckeWeil.Money.payRight _ _ _ q443 _ q448)
     have q450 := HeckeWeil.Money.payLeaf 1756846080000000000000 1756846080000000000000 q320
     let q451 := HeckeWeil.Money.scale 0 q319
     have q452 := HeckeWeil.Money.payRight _ _ _ q451 _ (HeckeWeil.Money.payLeft _ _ _ q322 _ q450)
     have q453 := HeckeWeil.Money.payRight _ _ _ q440 _ (HeckeWeil.Money.payLeft _ _ _ q334 _ q452)
     have q454 := HeckeWeil.Money.payLeft _ _ _ q378 _ (HeckeWeil.Money.payRight _ _ _ q443 _ q453)
     let q455 := HeckeWeil.Money.scale 3513692160000000000000 q320 + q322
     let q456 := q451 + q455
     let q457 := q456 + q334
     let q458 := q440 + q457
     let q459 := q443 + q458
     have q460 := HeckeWeil.Money.payScale 878423040000000000000 2 (q443 + (q440 + (q451 + q323 + q334)) + q378) (q459 + q378) q320 q454
     have q461 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (Nat.cast d) 2)
     have q462 := HeckeWeil.Money.payRight _ _ _ q343 _ (@HeckeWeil.Money.payRight 878423040000000000000 _ q347 q345 _ (@HeckeWeil.Money.payLeft 878423040000000000000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 878423040000000000000 _)))
     have q463 := HeckeWeil.Money.payLeft _ _ _ q377 _ (HeckeWeil.Money.payLeft _ _ _ q361 _ q462)
     have q464 := HeckeWeil.Money.payLeaf 1756846080000000000000 1756846080000000000000 (Real.log R)
     let q465 := HeckeWeil.Money.scale 0 (Real.log q346)
     have q466 := HeckeWeil.Money.payRight _ _ _ q345 _ (HeckeWeil.Money.payRight _ _ _ q465 _ q464)
     have q467 := HeckeWeil.Money.payLeft _ _ _ q361 _ (HeckeWeil.Money.payRight _ _ _ q343 _ q466)
     have q468 := HeckeWeil.Money.payRight _ _ _ q459 _ (HeckeWeil.Money.payLeft _ _ _ q377 _ q467)
     let q469 := q345 + (q465 + HeckeWeil.Money.scale 3513692160000000000000 (Real.log R))
     let q470 := q343 + q469
     have q471 := HeckeWeil.Money.payScale 878423040000000000000 2 (q459 + (q343 + (q345 + (q465 + HeckeWeil.Money.scale 1756846080000000000000 (Real.log R))) + q361 + q377)) (q459 + (q470 + q361 + q377)) (Real.log R) q468
     have q472 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog R 2)
     have q473 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q459 _ q463) q471 q472
     have q474 := HeckeWeil.Money.payRight _ _ _ q470 _ (@HeckeWeil.Money.payLeft 878423040000000000000 _ q353 q360 _ (@HeckeWeil.Money.payLeft 878423040000000000000 _ _ q352 _ (@HeckeWeil.Money.payLeaf 0 878423040000000000000 _)))
     have q475 := HeckeWeil.Money.payRight _ _ _ q459 _ (HeckeWeil.Money.payLeft _ _ _ q377 _ q474)
     have q476 := HeckeWeil.Money.payLeaf 2635269120000000000000 2635269120000000000000 (Real.log ε)
     let q477 := HeckeWeil.Money.scale 0 (Real.log q349)
     have q478 := HeckeWeil.Money.payRight _ _ _ q477 _ (HeckeWeil.Money.payLeft _ _ _ q351 _ q476)
     have q479 := HeckeWeil.Money.payRight _ _ _ q470 _ (HeckeWeil.Money.payLeft _ _ _ q360 _ q478)
     have q480 := HeckeWeil.Money.payRight _ _ _ q459 _ (HeckeWeil.Money.payLeft _ _ _ q377 _ q479)
     let q481 := q477 + (HeckeWeil.Money.scale 5270538240000000000000 (Real.log ε) + q351)
     let q482 := q470 + (q481 + q360)
     let q483 := q482 + q377
     let q484 := q459 + q483
     have q485 := HeckeWeil.Money.payScale 878423040000000000000 3 (q459 + (q470 + (q477 + q352 + q360) + q377)) q484 (Real.log ε) q480
     have q486 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog ε 3)
     have q487 := HeckeWeil.Money.stepLL _ _ _ q473 (HeckeWeil.Money.payLe _ _ _ _ _ _ q475 q485 q486)
     have q488 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q449 q460 q461) q487
     have q489 := HeckeWeil.Money.payRight _ _ _ q402 _ (@HeckeWeil.Money.payLeft 191655936000 q301 _ q435 q300 (@HeckeWeil.Money.payRight 191655936000 _ _ q299 q300 (@HeckeWeil.Money.payLeaf 191655936000 191655936000 q300)))
     have q490 := HeckeWeil.Money.payLeft _ _ _ q458 _ (HeckeWeil.Money.payRight _ _ _ q381 _ q489)
     let q491 := q301 + q435
     let q492 := q402 + q491
     let q493 := q381 + q492 + q458
     have q494 := HeckeWeil.Money.payScale 191655936 1000 (q493 + q483) q484 q300 (HeckeWeil.Money.payLeft _ _ _ q483 _ q490)
     have q495 := HeckeWeil.Money.payLeaf 191655936 191655936 (Real.log q363)
     have q496 := HeckeWeil.Money.payLeft _ _ _ q373 _ (HeckeWeil.Money.payLeft _ _ _ q367 _ q495)
     have q497 := HeckeWeil.Money.payRight _ _ _ q482 _ (HeckeWeil.Money.payLeft _ _ _ q376 _ q496)
     have q498 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (Focus.s F) 1000)
     have q499 := HeckeWeil.Money.payLe _ _ _ _ _ _ q494 (HeckeWeil.Money.payRight _ _ _ q493 _ q497) q498
     have q500 := HeckeWeil.Money.payLeft _ _ _ q492 _ (@HeckeWeil.Money.payRight 3549184000 _ q290 q380 q288 (@HeckeWeil.Money.payLeft 3549184000 _ q289 _ q288 (@HeckeWeil.Money.payLeaf 0 3549184000 q288)))
     let q501 := HeckeWeil.Money.scale 383311872 (Real.log q363)
     let q502 := q482 + (q501 + q367 + q373 + q376)
     have q503 := HeckeWeil.Money.payLeft _ _ _ q502 _ (HeckeWeil.Money.payLeft _ _ _ q458 _ q500)
     let q504 := HeckeWeil.Money.scale 0 q288 + (HeckeWeil.Money.scale 1756846079999808344064
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927449281587017
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let q505 := q380 + q504 + q492 + q458 + q502
     have q506 := HeckeWeil.Money.payScale 3549184000 1 q505 (q493 + q502) q288 q503
     have q507 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17568460799998083440640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _
       (@HeckeWeil.Money.payLeft 354918400000000000000000000000 _ _ q293 q15 (@HeckeWeil.Money.payLeaf 0 354918400000000000000000000000 q15))
     have q508 := HeckeWeil.Money.payLeft _ _ _ q492 _ (HeckeWeil.Money.payLeft _ _ _ q504 _ q507)
     have q509 := HeckeWeil.Money.payLeft _ _ _ q502 _ (HeckeWeil.Money.payLeft _ _ _ q458 _ q508)
     let q510 := HeckeWeil.Money.scale 17568460799998083440640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 354918400000000000000000000000 q15 + q293)
     let q511 := q510 + q504 + q492 + q458
     have q512 := HeckeWeil.Money.payScale 3549184000 100000000000000000000 q505 (q511 + q502) q15 q509
     have q513 := HeckeWeil.Money.payLe _ _ _ _ _ _ q506 q512 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.mulScale 99999999999999999999 0 q15))
     have q514 := HeckeWeil.Money.payLeft _ _ _ q373 _ (@HeckeWeil.Money.payRight 3549184000 _ q367 q501 q365 (@HeckeWeil.Money.payRight 3549184000 _ q366 q364 q365 (@HeckeWeil.Money.payLeaf 0 3549184000 q365)))
     have q515 := HeckeWeil.Money.payRight _ _ _ q482 _ (HeckeWeil.Money.payLeft _ _ _ q376 _ q514)
     have q516 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1756846079999808344064
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927449281587017
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 3549184000 q288)
     have q517 := HeckeWeil.Money.payLeft _ _ _ q492 _ (HeckeWeil.Money.payRight _ _ _ q510 _ q516)
     let q518 := HeckeWeil.Money.scale 0 q365
     let q519 := q501 + (q364 + q518) + q373
     have q520 := HeckeWeil.Money.payLeft _ _ _ (q482 + (q519 + q376)) _ (HeckeWeil.Money.payLeft _ _ _ q458 _ q517)
     have q521 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q511 _ q515) q520 (HeckeWeil.Money.weakenEq _ _ (Real.log_exp q288))
     have q522 := HeckeWeil.Money.payLeaf 0 1756846080000000000000 q375
     have q523 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1756846079999808344064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q522
     have q524 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q523
     have q525 := HeckeWeil.Money.payRight _ _ _ q482 _ (HeckeWeil.Money.payRight _ _ _ q519 _ q524)
     let q526 := q510 + q290 + q492 + q458
     have q527 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17568460799998083440640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _
       (@HeckeWeil.Money.payLeft 35136921600000000000000000000000 _ _ q293 q15 (@HeckeWeil.Money.payLeaf 354918400000000000000000000000 35136921600000000000000000000000 q15))
     have q528 := HeckeWeil.Money.payLeft _ _ _ q492 _ (HeckeWeil.Money.payLeft _ _ _ q290 _ q527)
     let q529 := HeckeWeil.Money.scale 0 q375
     let q530 := q529 + (HeckeWeil.Money.scale 1756846079999808344064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 3549184000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999 0))) + (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q531 := q482 + (q519 + q530)
     have q532 := HeckeWeil.Money.payLeft _ _ _ q531 _ (HeckeWeil.Money.payLeft _ _ _ q458 _ q528)
     let q533 := q385 + q492 + q458 + q531
     have q534 := HeckeWeil.Money.payScale 1756846080000000000000 20000000000 (q526 + q531) q533 q15 q532
     have q535 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q14 20000000000)
     have q536 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q526 _ q525) q534 q535
     have q537 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q499 q513) (HeckeWeil.Money.stepLL _ _ _ q521 q536)
     have q538 := HeckeWeil.Money.stepLL _ _ _ q447 (HeckeWeil.Money.stepLL _ _ _ q488 q537)
     have q539 := HeckeWeil.Money.payLeft _ _ _ q492 _ (@HeckeWeil.Money.payLeft 17568460799998083440640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q384 q290 _
       (@HeckeWeil.Money.payLeft 17568460799998083440640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q383 _
       (@HeckeWeil.Money.payLeaf 0 17568460799998083440640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
     have q540 := HeckeWeil.Money.payLeft _ _ _ q531 _ (HeckeWeil.Money.payLeft _ _ _ q458 _ q539)
     let q541 := HeckeWeil.Money.scale 0 1 + q383
     let q542 := q541 + q290
     let q543 := q542 + q492 + q458
     let q544 := q543 + q531
     have q545 := HeckeWeil.Money.payScale 1756846079999808344064 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q544 q533 1 q540
     have q546 := HeckeWeil.Money.payLeaf 1756846079999808344064 1756846079999808344064 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q547 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927449281587017 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ q546
     have q548 := HeckeWeil.Money.payRight _ _ _ q541 _ (HeckeWeil.Money.payRight _ _ _ q289 _ q547)
     have q549 := HeckeWeil.Money.payLeft _ _ _ q458 _ (HeckeWeil.Money.payLeft _ _ _ q492 _ q548)
     have q550 := HeckeWeil.Money.payScale 1756846079999808344064 1 q544 (q541 + (q289 + (HeckeWeil.Money.scale 3513692159999616688128
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927449281587017
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q492 + q458 + q531) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (HeckeWeil.Money.payLeft _ _ _ q531 _ q549)
     have q551 := HeckeWeil.Money.payLe _ _ _ _ _ _ q545 q550 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have q552 := HeckeWeil.Money.payLeaf 1756846079999808344064 1756846079999808344064 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q553 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q552
     have q554 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (HeckeWeil.Money.payRight _ _ _ q529 _ q553)
     have q555 := HeckeWeil.Money.payRight _ _ _ q482 _ (HeckeWeil.Money.payRight _ _ _ q519 _ q554)
     have q556 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q531 _ q549) (HeckeWeil.Money.payRight _ _ _ q543 _ q555) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
     have q557 := HeckeWeil.Money.payRight _ _ _ q542 _ (@HeckeWeil.Money.payLeft 878423039996834127872 _ q402 q491 _ (@HeckeWeil.Money.payLeft 878423039996834127872 _ _ q401 _
       (@HeckeWeil.Money.payLeaf 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000013428978007431344011081 878423039996834127872 _)))
     let q558 := q529 + (HeckeWeil.Money.scale 3513692159999616688128 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)))
     let q559 := q558 + (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 3549184000
       (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q560 := q519 + q559
     have q561 := HeckeWeil.Money.payLeft _ _ _ (q482 + q560) _ (HeckeWeil.Money.payLeft _ _ _ q458 _ q557)
     have q562 := HeckeWeil.Money.payLe _ _ _ _ _ _ q561 (@HeckeWeil.Money.payZero 878423039996834127872 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
     have q563 := HeckeWeil.Money.stepLL _ _ _ q551 (HeckeWeil.Money.stepLL _ _ _ q556 q562)
     have q564 := HeckeWeil.Money.payLeaf 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000013428978007427794827081 3549184000 (Real.log 1)
     have q565 := HeckeWeil.Money.payLeft _ _ _ q491 _ (HeckeWeil.Money.payLeft _ _ _ q401 _ q564)
     have q566 := HeckeWeil.Money.payLeft _ _ _ q458 _ (HeckeWeil.Money.payRight _ _ _ q542 _ q565)
     let q567 := q519 + (q529 + (HeckeWeil.Money.scale 3513692159999616688128 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 7098368000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 999999 0))) + (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q568 := HeckeWeil.Money.payLeft _ _ _ (q482 + q567) _ q566
     have q569 := HeckeWeil.Money.payLeaf 3549184000 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))
     have q570 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3513692159999616688128 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q569
     have q571 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (HeckeWeil.Money.payRight _ _ _ q529 _ q570)
     have q572 := HeckeWeil.Money.payRight _ _ _ q482 _ (HeckeWeil.Money.payRight _ _ _ q519 _ q571)
     let q573 := HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000013428978007431344011081 (Real.log 1) + q401 + q491
     have q574 := HeckeWeil.Money.payRight _ _ _ (q542 + q573 + q458) _ q572
     have q575 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q568 (HeckeWeil.Money.payNeg _ _ _ _ q574)
     have q576 := HeckeWeil.Money.payRight _ _ _ q481 _ (@HeckeWeil.Money.payRight 3549184000 q359 _ q357 _ (@HeckeWeil.Money.payRight 3549184000 _ _ q358 _ (@HeckeWeil.Money.payLeaf 3549184000 3549184000 _)))
     have q577 := HeckeWeil.Money.payLeft _ _ _ q567 _ (HeckeWeil.Money.payRight _ _ _ q470 _ q576)
     let q578 := HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000013428978007427794827081 (Real.log 1) + q401 + q491
     let q579 := q542 + q578 + q458
     have q580 := HeckeWeil.Money.payLe _ _ _ _ _ _ q575 (HeckeWeil.Money.payRight _ _ _ q579 _ q577) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 999999))
     have q581 := HeckeWeil.Money.payLeaf 3549184000 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
     have q582 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q581
     have q583 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q582
     have q584 := HeckeWeil.Money.payRight _ _ _ q519 _ (HeckeWeil.Money.payRight _ _ _ q558 _ q583)
     let q585 := q358 + HeckeWeil.Money.scale 7098368000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
     let q586 := q357 + q585
     let q587 := q481 + q586
     let q588 := q470 + q587
     have q589 := HeckeWeil.Money.payRight _ _ _ q579 _ (HeckeWeil.Money.payRight _ _ _ q588 _ q584)
     let q590 := q588 + q560
     let q591 := q588 + (q519 + (q558 + (HeckeWeil.Money.scale 7098368000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
     let q592 := q579 + q591
     have q593 := HeckeWeil.Money.payScale 3549184000 1 (q579 + q590) q592 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) q589
     have q594 := HeckeWeil.Money.payLeaf 3549184000 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))
     have q595 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q594
     have q596 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q595
     have q597 := HeckeWeil.Money.payRight _ _ _ q519 _ (HeckeWeil.Money.payRight _ _ _ q558 _ q596)
     have q598 := HeckeWeil.Money.payRight _ _ _ q579 _ (HeckeWeil.Money.payRight _ _ _ q588 _ q597)
     have q599 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 3549184000 _ _ q579 _ (@HeckeWeil.Money.payRight 3549184000 q560 q567 _ _ (HeckeWeil.Money.payRight _ _ _ q519 _ q571)))
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q593 q598) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 999999 15624 1 63 rfl))
     have q600 := HeckeWeil.Money.payLeaf 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927449281587017 21295104000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q601 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1756846079999808344064 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q600
     have q602 := HeckeWeil.Money.payRight _ _ _ q541 _ (HeckeWeil.Money.payRight _ _ _ q289 _ q601)
     have q603 := HeckeWeil.Money.payLeft _ _ _ q458 _ (HeckeWeil.Money.payLeft _ _ _ q578 _ q602)
     let q604 := q541 + (q289 + (HeckeWeil.Money.scale 1756846079999808344064
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927470576691017
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
     have q605 := HeckeWeil.Money.payScale 3549184000 6 q592 (q604 + q578 + q458 + q591) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q591 _ q603)
     have q606 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q605 (@HeckeWeil.Money.payLeft 3549184000 _ _ q591 _ (@HeckeWeil.Money.payLeft 3549184000 _ _ q458 _ (@HeckeWeil.Money.payRight 3549184000 q578 q573 q604 _ q565)))
     have q607 := HeckeWeil.Money.payLe _ _ _ _ _ _ q598 q606 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 63 1 6 0 rfl))
     have q608 := HeckeWeil.Money.stepLL _ _ _ q580 (HeckeWeil.Money.stepLL _ _ _ q599 q607)
     have q609 := HeckeWeil.Money.payLeaf 1756846079999808344064 10647552000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q610 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q609
     have q611 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q610
     have q612 := HeckeWeil.Money.payRight _ _ _ q519 _ (HeckeWeil.Money.payRight _ _ _ q558 _ q611)
     let q613 := q604 + q573 + q458
     have q614 := HeckeWeil.Money.payRight _ _ _ q613 _ (HeckeWeil.Money.payRight _ _ _ q588 _ q612)
     let q615 := q588 + (q519 + (q558 + (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1756846080010455896064 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))
     have q616 := HeckeWeil.Money.payScale 3549184000 3 (q613 + q590) (q613 + q615) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q614
     have q617 := HeckeWeil.Money.payLeaf 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000013428978007431344011081 3549184000 (Real.log 1)
     have q618 := HeckeWeil.Money.payLeft _ _ _ q491 _ (HeckeWeil.Money.payLeft _ _ _ q401 _ q617)
     have q619 := HeckeWeil.Money.payLeft _ _ _ q458 _ (HeckeWeil.Money.payRight _ _ _ q604 _ q618)
     have q620 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q616 (HeckeWeil.Money.payLeft _ _ _ q615 _ q619)
     have q621 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 3549184000 q590 q591 _ _ (HeckeWeil.Money.payRight _ _ _ q588 _ q584)) q620 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 15624 24 3 0 rfl))
     have q622 := HeckeWeil.Money.payLeaf 10647552000 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q623 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q622
     have q624 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q623
     have q625 := HeckeWeil.Money.payRight _ _ _ q519 _ (HeckeWeil.Money.payRight _ _ _ q558 _ q624)
     let q626 := q604 + (HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000013428978007434893195081 (Real.log 1) + q401 + q491) + q458
     have q627 := HeckeWeil.Money.payRight _ _ _ q626 _ (HeckeWeil.Money.payRight _ _ _ q588 _ q625)
     let q628 := q519 + (q558 + (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10647552000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 3549184000
       (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q629 := HeckeWeil.Money.payScale 1756846079999808344064 1 (q626 + (q588 + q628)) (q626 + (q588 + (q519 + (q558 + (HeckeWeil.Money.scale 3549184000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1756846080010455896064 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 3549184000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q627
     have q630 := HeckeWeil.Money.payLeaf 0 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have q631 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0))) _ q630
     have q632 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 1756846080010455896064 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q631
     have q633 := HeckeWeil.Money.payRight _ _ _ q519 _ (HeckeWeil.Money.payRight _ _ _ q558 _ q632)
     have q634 := HeckeWeil.Money.payRight _ _ _ q626 _ (HeckeWeil.Money.payRight _ _ _ q588 _ q633)
     have q635 := HeckeWeil.Money.payLeft _ _ _ q587 _ (@HeckeWeil.Money.payLeft 1756846079999808344064 q343 _ q469 _ (@HeckeWeil.Money.payLeft 1756846079999808344064 _ _ q342 _
       (@HeckeWeil.Money.payLeaf 1756846080000000000000 1756846079999808344064 _)))
     have q636 := HeckeWeil.Money.payRight _ _ _ q626 _ (HeckeWeil.Money.payLeft _ _ _ q628 _ q635)
     have q637 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q629 q634) q636 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
     have q638 := HeckeWeil.Money.payLeaf 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000008158439767470960002889 3513692159999616688128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q639 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1756846079999808344064 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q638
     have q640 := HeckeWeil.Money.payRight _ _ _ q541 _ (HeckeWeil.Money.payRight _ _ _ q289 _ q639)
     let q641 := HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927435084851017 (Real.log 1) + q401 + q491
     have q642 := HeckeWeil.Money.payLeft _ _ _ q458 _ (HeckeWeil.Money.payLeft _ _ _ q641 _ q640)
     let q643 := HeckeWeil.Money.scale 3513692159999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q342
     let q644 := q643 + q469 + q587
     let q645 := q644 + q628
     let q646 := q541 + (q289 + (HeckeWeil.Money.scale 1756846079999808344064
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000008158439767470960002889
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
     let q647 := q646 + q641
     let q648 := q647 + q458
     have q649 := HeckeWeil.Money.payScale 1756846079999808344064 2 (q648 + q645) (q604 + q641 + q458 + q645) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q645 _ q642)
     have q650 := HeckeWeil.Money.payLeaf 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927435084851017 1756846079999808344064 (Real.log 1)
     have q651 := HeckeWeil.Money.payLeft _ _ _ q491 _ (HeckeWeil.Money.payLeft _ _ _ q401 _ q650)
     have q652 := HeckeWeil.Money.payLeft _ _ _ q458 _ (HeckeWeil.Money.payRight _ _ _ q604 _ q651)
     have q653 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q649 (HeckeWeil.Money.payLeft _ _ _ q645 _ q652)
     have q654 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10647552000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q631
     have q655 := HeckeWeil.Money.payRight _ _ _ q519 _ (HeckeWeil.Money.payRight _ _ _ q558 _ q654)
     have q656 := HeckeWeil.Money.payRight _ _ _ q648 _ (HeckeWeil.Money.payRight _ _ _ q644 _ q655)
     have q657 := HeckeWeil.Money.payLe _ _ _ _ _ _ q653 q656 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
     have q658 := HeckeWeil.Money.stepLL _ _ _ q621 (HeckeWeil.Money.stepLL _ _ _ q637 q657)
     have q659 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (Nat.cast m))) _ (HeckeWeil.Money.payLeaf 0 3549184000 q314)
     have q660 := HeckeWeil.Money.payRight _ _ _ q439 _ (HeckeWeil.Money.payRight _ _ _ q313 _ q659)
     have q661 := HeckeWeil.Money.payRight _ _ _ q647 _ (HeckeWeil.Money.payLeft _ _ _ q457 _ q660)
     let q662 := q558 + (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) + HeckeWeil.Money.scale 10647552000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 3549184000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q663 := q519 + q662
     let q664 := q644 + q663
     have q665 := HeckeWeil.Money.payLeaf 3549184000 3549184000 (Real.log (Nat.cast m))
     have q666 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q314) _ q665
     have q667 := HeckeWeil.Money.payRight _ _ _ q439 _ (HeckeWeil.Money.payRight _ _ _ q313 _ q666)
     have q668 := HeckeWeil.Money.payRight _ _ _ q647 _ (HeckeWeil.Money.payLeft _ _ _ q457 _ q667)
     have q669 := HeckeWeil.Money.payLeaf 3549184000 3549184000 q312
     let q670 := HeckeWeil.Money.scale 0 q314 + HeckeWeil.Money.scale 7098368000 (Real.log (Nat.cast m))
     have q671 := HeckeWeil.Money.payRight _ _ _ q439 _ (HeckeWeil.Money.payLeft _ _ _ q670 _ q669)
     have q672 := HeckeWeil.Money.payRight _ _ _ q647 _ (HeckeWeil.Money.payLeft _ _ _ q457 _ q671)
     have q673 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q664 _ q668) (HeckeWeil.Money.payLeft _ _ _ q664 _ q672)
     have q674 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
     have q675 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
     have q676 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
     have q677 := HeckeWeil.Money.NormLemma.tr _ _ _ q674 (HeckeWeil.Money.NormLemma.tr _ _ _ q675 q676)
     have q678 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q677
     have q679 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q678
     have q680 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
     have q681 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q679 q680)
     have q682 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q681 (HeckeWeil.Money.NormLemma.tr _ _ _ q173 q174)
     have q683 := HeckeWeil.Money.NormLemma.tr _ _ _ q682 (@HeckeWeil.Money.NormLemma.tr _ _ q292 (@HeckeWeil.Money.NormLemma.tiass' _ _ q15) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q15 q15
       (@HeckeWeil.Money.NormLemma.qp_mul 99999999999999999999 0 99 0 9999999999999999999999 0 rfl) (HeckeWeil.Money.NormLemma.rr q15)))
     have q684 := HeckeWeil.Money.Translate.r_le q5 q287 _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q262 q263) (HeckeWeil.Money.NormLemma.co Real.exp _ _ q683)
     have q689 := HeckeWeil.Money.payLeaf 5270538239996450816000 3549184000 (Real.log ε)
     have q690 := HeckeWeil.Money.payRight _ _ _ q477 _ (HeckeWeil.Money.payLeft _ _ _ q351 _ q689)
     let q691 := q465 + HeckeWeil.Money.scale 3513692159996450816000 (Real.log R)
     let q692 := q345 + q691
     let q693 := q643 + q692
     have q694 := HeckeWeil.Money.payRight _ _ _ q693 _ (HeckeWeil.Money.payLeft _ _ _ q586 _ q690)
     let q695 := q647 + (q439 + (HeckeWeil.Money.scale 7098368000 q312 + q670) + q457)
     have q696 := HeckeWeil.Money.payRight _ _ _ q695 _ (HeckeWeil.Money.payLeft _ _ _ q663 _ q694)
     have q697 := HeckeWeil.Money.payRight _ _ _ q643 _ (@HeckeWeil.Money.payRight 3549184000 q691 _ q345 _ (@HeckeWeil.Money.payRight 3549184000 _ _ q465 _ (@HeckeWeil.Money.payLeaf 3513692159996450816000 3549184000 _)))
     have q698 := HeckeWeil.Money.payLeft _ _ _ q663 _ (HeckeWeil.Money.payLeft _ _ _ q587 _ q697)
     have q699 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q696 (HeckeWeil.Money.payRight _ _ _ q695 _ q698)
     let q700 := HeckeWeil.Money.scale 5270538239996450816000 (Real.log ε) + q351
     let q701 := q477 + q700
     have q702 := HeckeWeil.Money.payRight _ _ _ q701 _ (@HeckeWeil.Money.payLeft 3549184000 q357 _ q585 _ (@HeckeWeil.Money.payRight 3549184000 _ _ q356 _ (@HeckeWeil.Money.payLeaf 3549184000 3549184000 _)))
     have q703 := HeckeWeil.Money.payLeft _ _ _ q663 _ (HeckeWeil.Money.payRight _ _ _ q693 _ q702)
     have q704 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ he hR')
     have q705 := HeckeWeil.Money.payLe _ _ _ _ _ _ q699 (HeckeWeil.Money.payRight _ _ _ q695 _ q703) (HeckeWeil.Money.flipEq _ _ q704)
     let q706 := q313 + q670
     have q707 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log q234)) _ (HeckeWeil.Money.payLeaf 0 3549184000 q309)
     have q708 := HeckeWeil.Money.payLeft _ _ _ q706 _ (HeckeWeil.Money.payRight _ _ _ q308 _ q707)
     have q709 := HeckeWeil.Money.payRight _ _ _ q647 _ (HeckeWeil.Money.payLeft _ _ _ q457 _ q708)
     let q710 := q693 + (q701 + (q356 + HeckeWeil.Money.scale 7098368000 (Real.log q270) + q585)) + q663
     have q711 := HeckeWeil.Money.payLeft _ _ _ q457 _ (@HeckeWeil.Money.payLeft 3549184000 _ q311 q706 _ (@HeckeWeil.Money.payRight 3549184000 _ q310 q308 _ (@HeckeWeil.Money.payRight 3549184000 _ _ _ _ q432)))
     have q712 := HeckeWeil.Money.payLeft _ _ _ q710 _ (HeckeWeil.Money.payRight _ _ _ q647 _ q711)
     have q713 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q710 _ q709) q712
     have q719 := fun (q714 : 0 < q242) (q715 : @LE.le ℝ _ 0 (Nat.cast m)) => have q718 := (fun (q716 : q235 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q715 q716) q714 :); (HeckeWeil.Money.refuteLe _ _ q718 :)
     have q722 := HeckeWeil.Money.payLeaf 3549184000 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
     have q723 := HeckeWeil.Money.payRight _ _ _ q357 _ (HeckeWeil.Money.payRight _ _ _ q358 _ q722)
     have q724 := HeckeWeil.Money.payRight _ _ _ q693 _ (HeckeWeil.Money.payRight _ _ _ q701 _ q723)
     let q725 := q311 + q706 + q457
     let q726 := q647 + q725
     have q727 := HeckeWeil.Money.payRight _ _ _ q726 _ (HeckeWeil.Money.payLeft _ _ _ q663 _ q724)
     have q728 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q727 (@HeckeWeil.Money.payRight 3549184000 _ q710 q726 _ q703)
     have q729 := HeckeWeil.Money.payRight _ _ _ q701 _ (@HeckeWeil.Money.payRight 3549184000 q359 _ q357 _ (@HeckeWeil.Money.payLeft 3549184000 q358 _ _ _ (@HeckeWeil.Money.payLeaf 3549184000 3549184000 _)))
     have q730 := HeckeWeil.Money.payLeft _ _ _ q663 _ (HeckeWeil.Money.payRight _ _ _ q693 _ q729)
     have q731 := HeckeWeil.Money.payLe _ _ _ _ _ _ q728 (HeckeWeil.Money.payRight _ _ _ q726 _ q730) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.mulLogP _ q270 q271))
     have q734 := HeckeWeil.Money.payLeft _ _ _ q373 _ (@HeckeWeil.Money.payRight 191655936 _ _ q501 _ (@HeckeWeil.Money.payLeft 191655936 _ q364 q518 _ (@HeckeWeil.Money.payLeaf 0 191655936 _)))
     let q735 := HeckeWeil.Money.scale 7098368000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999 * q270)) + HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
     let q736 := q701 + (q357 + q735)
     have q737 := HeckeWeil.Money.payRight _ _ _ (q693 + q736) _ (HeckeWeil.Money.payLeft _ _ _ q662 _ q734)
     have q738 := HeckeWeil.Money.payLeft _ _ _ q736 _ (@HeckeWeil.Money.payLeft 191655936 q643 _ q692 _ (@HeckeWeil.Money.payLeft 191655936 _ _ q342 _ (@HeckeWeil.Money.payLeaf 3513692159999808344064 191655936 _)))
     let q739 := HeckeWeil.Money.scale 0 (Real.log q176)
     let q740 := q501 + (q739 + q518)
     let q741 := q740 + q373 + q662
     have q742 := HeckeWeil.Money.payRight _ _ _ q726 _ (HeckeWeil.Money.payLeft _ _ _ q741 _ q738)
     have q743 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927435084851017 (Real.log 1)) _
       (@HeckeWeil.Money.payLeft 191655936 q296 _ q400 q295 (@HeckeWeil.Money.payLeaf 1756846080000000000000 191655936 q295))
     have q744 := HeckeWeil.Money.payRight _ _ _ q646 _ (HeckeWeil.Money.payLeft _ _ _ q491 _ q743)
     let q745 := HeckeWeil.Money.scale 3513692160000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q342 + q692 + q736 + q741
     have q746 := HeckeWeil.Money.payLeft _ _ _ q745 _ (HeckeWeil.Money.payLeft _ _ _ q725 _ q744)
     have q747 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Focus.s F))
     have q748 := HeckeWeil.Money.Translate.yes _ _ q747 (@Focus.two E F)
     have q749 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0) q748
     have q750 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Focus.s F)) (HeckeWeil.Money.NormLemma.qp_nat 999)
     have q751 := HeckeWeil.Money.NormLemma.tr _ _ _ q750 (HeckeWeil.Money.NormLemma.rpnat (Focus.s F) 999)
     have q752 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Focus.s F) 1000) q751
     have q753 := HeckeWeil.Money.Translate.r_le _ (Param.L u) _ _ q752 (HeckeWeil.Money.NormLemma.tr _ _ _ q173 q174)
     have q754 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 1000 q749) (HeckeWeil.Money.Translate.yes _ _ q753 hs)
     have q755 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q754)
     have q756 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q726 _ q737) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q742 q746) q755
     let q757 := HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927435084851017 (Real.log 1) + (HeckeWeil.Money.scale 1756846080000191655936 q295 + q400)
     have q758 := HeckeWeil.Money.payRight _ _ _ q757 _ (@HeckeWeil.Money.payRight 3549184000 _ q435 q301 q302 (@HeckeWeil.Money.payLeft 3549184000 _ _ _ q302 (@HeckeWeil.Money.payLeaf 3549184000 3549184000 q302)))
     let q759 := HeckeWeil.Money.scale 0 (Real.log F.b) + q310
     let q760 := q759 + q706
     let q761 := q760 + q457
     have q762 := HeckeWeil.Money.payLeft _ _ _ q761 _ (HeckeWeil.Money.payRight _ _ _ q646 _ q758)
     have q763 := HeckeWeil.Money.payLeaf 0 3549184000 (Real.log F.b)
     have q764 := HeckeWeil.Money.payLeft _ _ _ q706 _ (HeckeWeil.Money.payLeft _ _ _ q310 _ q763)
     have q765 := HeckeWeil.Money.payRight _ _ _ (q646 + (q757 + q491)) _ (HeckeWeil.Money.payLeft _ _ _ q457 _ q764)
     have q766 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q745 _ q762) (HeckeWeil.Money.payLeft _ _ _ q745 _ q765)
     have q767 := HeckeWeil.Money.payRight _ _ _ q646 _ (@HeckeWeil.Money.payRight 3549184000 _ q305 q757 _ (@HeckeWeil.Money.payRight 3549184000 _ q304 q301 _ (@HeckeWeil.Money.payRight 3549184000 _ q303 _ _ q425)))
     have q768 := HeckeWeil.Money.payLeft _ _ _ q745 _ (HeckeWeil.Money.payLeft _ _ _ q761 _ q767)
     have q769 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q219) (HeckeWeil.Money.DB.evenPos _ 40 q749)
     have q770 := HeckeWeil.Money.DB.mulPP _ _ q769 (HeckeWeil.Money.stepTL _ _ _ q271 q283)
     have q771 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q770)
     have q772 := HeckeWeil.Money.payRight _ _ _ q456 _ (@HeckeWeil.Money.payRight 878423040000000000000 _ _ q328 q329 (@HeckeWeil.Money.payLeft 878423040000000000000 _ q330 q333 q329
       (@HeckeWeil.Money.payLeaf 0 878423040000000000000 q329)))
     let q773 := q646 + (HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927435084851017
       (Real.log 1) + (HeckeWeil.Money.scale 878423040000191655936 q295 + q400) + q305)
     have q774 := HeckeWeil.Money.payRight _ _ _ q773 _ (HeckeWeil.Money.payRight _ _ _ q760 _ q772)
     have q775 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927435084851017 (Real.log 1)) _
       (@HeckeWeil.Money.payLeft 878423040000000000000 _ _ q400 q295 (@HeckeWeil.Money.payLeaf 878423040000191655936 878423040000000000000 q295))
     have q776 := HeckeWeil.Money.payRight _ _ _ q646 _ (HeckeWeil.Money.payLeft _ _ _ q305 _ q775)
     have q777 := HeckeWeil.Money.payLeft _ _ _ q745 _ (HeckeWeil.Money.payLeft _ _ _ q761 _ q776)
     have q778 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q745 _ q774) q777
     let q779 := HeckeWeil.Money.scale 0 q329
     let q780 := q779 + q333
     have q781 := HeckeWeil.Money.payLeaf 878423040000000000000 878423040000000000000 q326
     have q782 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 878423040000000000000 q324) _ q781
     have q783 := HeckeWeil.Money.payRight _ _ _ q456 _ (HeckeWeil.Money.payLeft _ _ _ q780 _ q782)
     have q784 := HeckeWeil.Money.payRight _ _ _ q773 _ (HeckeWeil.Money.payRight _ _ _ q760 _ q783)
     have q785 := HeckeWeil.Money.Translate.n_lt _ _ _ _ HeckeWeil.Money.Translate.nzero (HeckeWeil.Money.NormLemma.rr (Nat.cast j))
     have q786 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast k))
     have q787 := HeckeWeil.Money.DB.addPN _ _ (HeckeWeil.Money.Translate.yes _ _ q785 hj) q786
     have q792 := fun (q788 : 0 < q176) => have q791 := (fun (q789 : q15 ≤ 0) => have q790 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q15) q789 :); (HeckeWeil.Money.absurdLe _ _ q790 q788 :) :);
       (HeckeWeil.Money.refuteLe _ _ q791 :)
     have q793 := HeckeWeil.Money.DB.mulPP _ _ q787 (HeckeWeil.Money.protectCut _ q792 q754)
     have q794 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q793)
     have q795 := HeckeWeil.Money.payLe _ _ _ _ _ _ q778 (HeckeWeil.Money.payLeft _ _ _ q745 _ q784) q794
     have q796 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q766 q768 q771) q795
     have q797 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3513692160000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 878423040000000000000 _ _ q340 q341
       (@HeckeWeil.Money.payLeaf 0 878423040000000000000 q341))
     have q798 := HeckeWeil.Money.payLeft _ _ _ q736 _ (HeckeWeil.Money.payLeft _ _ _ q692 _ q797)
     let q799 := HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927435084851017 (Real.log 1) + (HeckeWeil.Money.scale 191655936 q295 + q400) + q305
     let q800 := q646 + q799
     let q801 := q760 + (q456 + (HeckeWeil.Money.scale 878423040000000000000 q324 + HeckeWeil.Money.scale 1756846080000000000000 q326 + q780))
     let q802 := q800 + q801
     have q803 := HeckeWeil.Money.payRight _ _ _ q802 _ (HeckeWeil.Money.payLeft _ _ _ q741 _ q798)
     have q804 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927435084851017 (Real.log 1)) _
       (@HeckeWeil.Money.payLeft 878423040000000000000 _ _ q400 q295 (@HeckeWeil.Money.payLeaf 191655936 878423040000000000000 q295))
     have q805 := HeckeWeil.Money.payRight _ _ _ q646 _ (HeckeWeil.Money.payLeft _ _ _ q305 _ q804)
     have q806 := HeckeWeil.Money.payLeft _ _ _ q745 _ (HeckeWeil.Money.payLeft _ _ _ q801 _ q805)
     have q807 := HeckeWeil.Money.payLeaf 878423040000000000000 878423040000000000000 q339
     let q808 := HeckeWeil.Money.scale 0 q341
     have q809 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3513692160000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeft _ _ _ q808 _ q807)
     have q810 := HeckeWeil.Money.payLeft _ _ _ q736 _ (HeckeWeil.Money.payLeft _ _ _ q692 _ q809)
     have q811 := HeckeWeil.Money.payRight _ _ _ q802 _ (HeckeWeil.Money.payLeft _ _ _ q741 _ q810)
     have q812 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast j))
     have q817 := fun (q813 : 0 ≤ q176) => have q816 := (fun (q814 : q15 < 0) => have q815 := (HeckeWeil.Money.DB.Same.neg (HeckeWeil.Money.DB.scaleSame 99 0 q15) q814 :); (HeckeWeil.Money.absurdLt _ _ q815 q813 :) :);
       (HeckeWeil.Money.refuteLt _ _ q816 :)
     have q818 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN (Focus.s F) 500) (HeckeWeil.Money.Translate.yes _ _ q753 hs)
     have q819 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.addNN _ _ q812 q786) (HeckeWeil.Money.protectCut _ q817 q818)
     have q820 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 q325) q819
     have q821 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.addPN _ _ ht q820) (HeckeWeil.Money.protectCut _ q792 q754)
     have q822 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q821)
     have q823 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q803 q806) q811 q822
     have q824 := HeckeWeil.Money.payLeaf 2635269120000000000000 878423040000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have q825 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1756846080000000000000 q339 + q808) _ q824
     have q826 := HeckeWeil.Money.payLeft _ _ _ q736 _ (HeckeWeil.Money.payLeft _ _ _ q692 _ q825)
     have q827 := HeckeWeil.Money.payRight _ _ _ (q800 + (q760 + (q456 + (q328 + q780)))) _ (HeckeWeil.Money.payLeft _ _ _ q741 _ q826)
     have q828 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q827 (@HeckeWeil.Money.payLeft 878423040000000000000 _ q802 _ q326 (@HeckeWeil.Money.payRight 878423040000000000000 _ q801 q800 q326 (HeckeWeil.Money.payRight _ _ _ q760 _ q783)))
     have q829 := HeckeWeil.Money.payRight _ _ _ q456 _ (@HeckeWeil.Money.payRight 878423040000000000000 q780 _ q328 q332 (@HeckeWeil.Money.payRight 878423040000000000000 q333 _ q779 q332
       (@HeckeWeil.Money.payLeaf 878423040000000000000 878423040000000000000 q332)))
     have q830 := HeckeWeil.Money.payRight _ _ _ q800 _ (HeckeWeil.Money.payRight _ _ _ q760 _ q829)
     have q831 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2635269120000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (HeckeWeil.Money.scale 1756846080000000000000 q339 + q808) + q692 + q736 + q741) _ q830
     have q832 := HeckeWeil.Money.payLe _ _ _ _ _ _ q828 q831 (@HeckeWeil.Money.flipEq q332 _ (@HeckeWeil.Money.DB.mulLogP _ q325 (@HeckeWeil.Money.DB.Same.pos q325 q331 (HeckeWeil.Money.DB.scaleSame 99 0 q325) q793)))
     have q833 := HeckeWeil.Money.payLeaf 1756846080000000000000 878423040000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have q834 := HeckeWeil.Money.payLeft _ _ _ (q340 + q808) _ q833
     have q835 := HeckeWeil.Money.payLeft _ _ _ q736 _ (HeckeWeil.Money.payLeft _ _ _ q692 _ q834)
     let q836 := HeckeWeil.Money.scale 1756846080000000000000 q332
     let q837 := q779 + q836
     let q838 := q328 + q837
     let q839 := q800 + (q760 + (q456 + q838))
     have q840 := HeckeWeil.Money.payRight _ _ _ q839 _ (HeckeWeil.Money.payLeft _ _ _ q741 _ q835)
     have q841 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2635269120000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeft _ _ _ q808 _ q807)
     have q842 := HeckeWeil.Money.payLeft _ _ _ q736 _ (HeckeWeil.Money.payLeft _ _ _ q692 _ q841)
     have q843 := HeckeWeil.Money.payRight _ _ _ q839 _ (HeckeWeil.Money.payLeft _ _ _ q741 _ q842)
     let q844 := HeckeWeil.Money.scale 1756846080000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q340 + q808)
     have q845 := HeckeWeil.Money.payRight _ _ _ q844 _ (@HeckeWeil.Money.payLeft 878423040000000000000 q345 _ q691 q344 (@HeckeWeil.Money.payLeaf 878423040000000000000 878423040000000000000 q344))
     have q846 := HeckeWeil.Money.payLeft _ _ _ q741 _ (HeckeWeil.Money.payLeft _ _ _ q736 _ q845)
     have q847 := HeckeWeil.Money.DB.mulLogP _ _ (@HeckeWeil.Money.DB.Same.pos q338 _ (@HeckeWeil.Money.DB.scaleSame 99 0 q338) q821)
     have q848 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q840 q843) (HeckeWeil.Money.payRight _ _ _ q839 _ q846) (HeckeWeil.Money.flipEq _ _ q847)
     have q849 := HeckeWeil.Money.stepLL _ _ _ q823 (HeckeWeil.Money.stepLL _ _ _ q832 q848)
     have q850 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q756 q796) q849
     have q851 := HeckeWeil.Money.payRight _ _ _ q701 _ (@HeckeWeil.Money.payLeft 878423040000000000000 _ q357 q735 q355 (@HeckeWeil.Money.payLeft 878423040000000000000 _ q356 _ q355 (@HeckeWeil.Money.payLeaf 0 878423040000000000000 q355)))
     let q852 := HeckeWeil.Money.scale 1756846080000000000000 q344
     have q853 := HeckeWeil.Money.payRight _ _ _ (q844 + (q852 + q691)) _ q851
     have q854 := HeckeWeil.Money.payRight _ _ _ q839 _ (HeckeWeil.Money.payLeft _ _ _ q741 _ q853)
     have q855 := HeckeWeil.Money.payRight _ _ _ q844 _ (@HeckeWeil.Money.payRight 878423040000000000000 q691 _ q852 _ (@HeckeWeil.Money.payLeft 878423040000000000000 q465 _ _ _ (@HeckeWeil.Money.payLeaf 0 878423040000000000000 _)))
     let q856 := HeckeWeil.Money.scale 0 q355 + HeckeWeil.Money.scale 3549184000 (Real.log q270)
     let q857 := q856 + q735
     have q858 := HeckeWeil.Money.payLeft _ _ _ (q701 + q857) _ q855
     have q859 := HeckeWeil.Money.payRight _ _ _ q839 _ (HeckeWeil.Money.payLeft _ _ _ q741 _ q858)
     have q860 := HeckeWeil.Money.payLeft _ _ _ q857 _ (@HeckeWeil.Money.payRight 878423040000000000000 q700 _ q477 _ (@HeckeWeil.Money.payRight 878423040000000000000 q351 _ _ _
       (@HeckeWeil.Money.payLeaf 878423040000000000000 878423040000000000000 _)))
     let q861 := q844 + (q852 + (HeckeWeil.Money.scale 878423040000000000000 (Real.log q346) + HeckeWeil.Money.scale 3513692159996450816000 (Real.log R)))
     have q862 := HeckeWeil.Money.payLeft _ _ _ q741 _ (HeckeWeil.Money.payRight _ _ _ q861 _ q860)
     have q863 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q859 (HeckeWeil.Money.payRight _ _ _ q839 _ q862)
     have q864 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.tr _ _ _ q173 q174)
     have q865 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.ticomm q2 q176) (@HeckeWeil.Money.NormLemma.tr _ q18 q331 (@HeckeWeil.Money.NormLemma.tiass _ q15 q2) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q16 q325
       (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q15 q2)))
     have q866 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr τ) (HeckeWeil.Money.NormLemma.tr _ _ _ q864 q865)
     have q867 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q173 q174) q866
     have q868 := HeckeWeil.Money.NormLemma.tr _ _ _ q867 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q15 q337) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q338 (@HeckeWeil.Money.NormLemma.rr _)
       (@HeckeWeil.Money.NormLemma.ticomm q15 q337)))
     have q869 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr ε) (HeckeWeil.Money.NormLemma.qp_nat 2)
     have q870 := HeckeWeil.Money.NormLemma.tr _ _ _ q869 (HeckeWeil.Money.NormLemma.rpnat ε 2)
     have q871 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN ε 3) q870
     have q872 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr R) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have q873 := HeckeWeil.Money.NormLemma.tr _ _ _ q872 (HeckeWeil.Money.NormLemma.rpnat R 1)
     have q874 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN R 2) q873
     have q875 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q871 q874
     have q876 := HeckeWeil.Money.NormLemma.tr _ _ _ q875 (HeckeWeil.Money.NormLemma.ticomm q349 q346)
     have q877 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q876 (HeckeWeil.Money.NormLemma.rr (Nat.cast j))
     have q878 := HeckeWeil.Money.NormLemma.tiass q346 q349 (Nat.cast j)
     have q879 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast d)) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have q880 := HeckeWeil.Money.NormLemma.tr _ _ _ q879 (HeckeWeil.Money.NormLemma.rpnat (Nat.cast d) 1)
     have q881 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast d) 2) q880
     have q882 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q877 q878) q881
     have q883 := HeckeWeil.Money.NormLemma.tiass q346 (q349 * Nat.cast j) q318
     have q884 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q346) (@HeckeWeil.Money.NormLemma.tr _ _ q350 (@HeckeWeil.Money.NormLemma.tiass q349 _ q318) (@HeckeWeil.Money.NormLemma.co₂ _ q349 q349 _ q321
       (@HeckeWeil.Money.NormLemma.rr q349) (@HeckeWeil.Money.NormLemma.ticomm _ q318)))
     have q885 := HeckeWeil.Money.NormLemma.tr _ _ _ q882 (HeckeWeil.Money.NormLemma.tr _ _ _ q883 q884)
     have q886 := HeckeWeil.Money.Translate.r_le (Param.L u * (τ + q2 * Param.L u)) _ _ _ q868 q885
     have q887 := HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.DB.Same.pos q338 _ (@HeckeWeil.Money.DB.scaleSame 99 0 q338) q821) (HeckeWeil.Money.Translate.yes _ _ q886 mesh)
     have q888 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q887)
     have q889 := HeckeWeil.Money.payRight _ _ _ q861 _ (@HeckeWeil.Money.payLeft 878423040000000000000 q701 _ q857 _ (@HeckeWeil.Money.payLeft 878423040000000000000 q477 _ q700 _ (@HeckeWeil.Money.payLeaf 0 878423040000000000000 _)))
     have q890 := HeckeWeil.Money.payRight _ _ _ q839 _ (HeckeWeil.Money.payLeft _ _ _ q741 _ q889)
     have q891 := HeckeWeil.Money.payLeft _ _ _ q838 _ (@HeckeWeil.Money.payRight 878423040000000000000 q455 _ q451 _ (@HeckeWeil.Money.payRight 878423040000000000000 q322 _ _ _
       (@HeckeWeil.Money.payLeaf 878423040000000000000 878423040000000000000 _)))
     have q892 := HeckeWeil.Money.payRight _ _ _ q800 _ (HeckeWeil.Money.payRight _ _ _ q760 _ q891)
     let q893 := HeckeWeil.Money.scale 878423040000000000000 (Real.log q349) + q700 + q857
     let q894 := q861 + q893
     let q895 := q894 + q741
     have q896 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q890 (HeckeWeil.Money.payLeft _ _ _ q895 _ q892)
     have q902 := fun (q897 : 0 < q354) (q898 : 0 ≤ q346) => have q901 := (fun (q899 : q350 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q898 q899) q897 :); (HeckeWeil.Money.refuteLe _ _ q901 :)
     have q903 := HeckeWeil.Money.protectCut _ q902 q887 (HeckeWeil.Money.DB.evenNN R 1)
     have q904 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q903)
     have q905 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q839 _ q862) q896 q904
     have q906 := HeckeWeil.Money.payRight _ _ _ q760 _ (@HeckeWeil.Money.payLeft 878423040000000000000 q456 _ q838 q319 (@HeckeWeil.Money.payLeft 878423040000000000000 q451 _ q455 q319
       (@HeckeWeil.Money.payLeaf 0 878423040000000000000 q319)))
     have q907 := HeckeWeil.Money.payLeft _ _ _ q895 _ (HeckeWeil.Money.payRight _ _ _ q800 _ q906)
     let q908 := HeckeWeil.Money.scale 878423040000000000000 q319 + q455
     have q909 := HeckeWeil.Money.payRight _ _ _ q908 _ (@HeckeWeil.Money.payLeft 878423040000000000000 q328 _ q837 q324 (@HeckeWeil.Money.payLeft 878423040000000000000 _ _ q327 q324
       (@HeckeWeil.Money.payLeaf 878423040000000000000 878423040000000000000 q324)))
     have q910 := HeckeWeil.Money.payRight _ _ _ q800 _ (HeckeWeil.Money.payRight _ _ _ q760 _ q909)
     have q911 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q907 (HeckeWeil.Money.payLeft _ _ _ q895 _ q910)
     have q917 := fun (q912 : 0 < q350) (q913 : 0 ≤ q349) => have q916 := (fun (q914 : q321 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q913 q914) q912 :); (HeckeWeil.Money.refuteLe _ _ q916 :)
     have q918 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame ε 1) (HeckeWeil.Money.relax _ _ he)
     have q919 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q917 q903 q918)
     have q920 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q895 _ q892) q911 (HeckeWeil.Money.weakenEq _ _ q919)
     have q921 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q854 q863 q888) (HeckeWeil.Money.stepLL _ _ _ q905 q920)
     have q922 := HeckeWeil.Money.payLeaf 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000009915285847428178138953 1756846079999808344064 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q923 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1756846079999808344064 q370 + HeckeWeil.Money.scale 0 q371) _ q922
     have q924 := HeckeWeil.Money.payLeft _ _ _ q662 _ (HeckeWeil.Money.payRight _ _ _ q740 _ q923)
     let q925 := q908 + (HeckeWeil.Money.scale 1756846080000000000000 q324 + q327 + q837)
     let q926 := q760 + q925
     let q927 := q800 + q926
     have q928 := HeckeWeil.Money.payRight _ _ _ q927 _ (HeckeWeil.Money.payRight _ _ _ q894 _ q924)
     have q929 := HeckeWeil.Money.payLeaf 0 1756846079999808344064 q371
     have q930 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1756846079999808344064 q370) _ q929
     have q931 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927427986483017 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q930
     have q932 := HeckeWeil.Money.payLeft _ _ _ q662 _ (HeckeWeil.Money.payRight _ _ _ q740 _ q931)
     have q933 := HeckeWeil.Money.payRight _ _ _ q927 _ (HeckeWeil.Money.payRight _ _ _ q894 _ q932)
     have q934 := HeckeWeil.Money.payLeaf 1756846079999808344064 1756846079999808344064 q370
     have q935 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q371) _ q934
     have q936 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000009915285847428178138953 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q935
     have q937 := HeckeWeil.Money.payLeft _ _ _ q662 _ (HeckeWeil.Money.payRight _ _ _ q740 _ q936)
     have q938 := HeckeWeil.Money.payRight _ _ _ q927 _ (HeckeWeil.Money.payRight _ _ _ q894 _ q937)
     let q940 := HeckeWeil.Money.scale 1 q176
     let q941 := HeckeWeil.Money.scale 100 q15
     let q943 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q368)
     let q948 := HeckeWeil.Money.scale 0 q176
     let q949 := HeckeWeil.Money.scale 1 q363 + (HeckeWeil.Money.scale 100 q369 + HeckeWeil.Money.scale 100 q943)
     let q950 := q941 + q948 + q949
     let q951 := q941 + q940
     have q952 := HeckeWeil.Money.payScale 1 1 q950 (q951 + q949) q176 (@HeckeWeil.Money.payLeft 1 _ _ _ q176 (@HeckeWeil.Money.payRight 1 _ q940 q941 q176 (@HeckeWeil.Money.payLeaf 0 1 q176)))
     let q953 := HeckeWeil.Money.scale 200 q15 + q948
     have q954 := HeckeWeil.Money.payScale 1 100 q950 (q953 + q949) q15 (@HeckeWeil.Money.payLeft 100 _ _ q949 q15 (@HeckeWeil.Money.payLeft 100 q941 _ q948 q15 (@HeckeWeil.Money.payLeaf 100 100 q15)))
     have q956 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q369) _ (HeckeWeil.Money.payLeaf 0 100 q943)
     have q957 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q363) _ q956
     have q958 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q943) _ (HeckeWeil.Money.payLeaf 100 100 q369)
     have q959 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q363) _ q958
     have q961 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q369 + HeckeWeil.Money.scale 0 q943) _ (HeckeWeil.Money.payLeaf 0 1 q363)
     have q962 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q15) _ (HeckeWeil.Money.payLeaf 0 1 q176)
     have q963 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q363 + (HeckeWeil.Money.scale 200 q369 + HeckeWeil.Money.scale 0 q943)) _ q962
     have q971 := fun (q939 : q940 = q941) (q942 : q943 = q369) (q944 : q363 ≤ q176) (q945 : 0 < q363) (q946 : q15 ≤ q943) => have q955 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q952 q954 (HeckeWeil.Money.weakenEq _ _ q939) :);
       have q960 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q953 _ q957) (HeckeWeil.Money.payRight _ _ _ q953 _ q959) (HeckeWeil.Money.weakenEq _ _ q942) :); have q964 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ q953 _ q961) q963 q944 :); have q965 := (HeckeWeil.Money.stepLL _ _ _ q955 (HeckeWeil.Money.stepLL _ _ _ q960 q964) :); have q966 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payLeft 100 q951 _ _ q15 (@HeckeWeil.Money.payLeft 100 q941 _ q940 q15 (@HeckeWeil.Money.payLeaf 100 100 q15))) (@HeckeWeil.Money.payRight 100 _ q949 q951 q943 q957) q946 :); have q970 := (fun (q947 : q369 ≤ 0) =>
       have q967 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q369 _ (@HeckeWeil.Money.payRight 100 _ _ _ q369 q959) (@HeckeWeil.Money.payZero 100 _) q947) q966 :); have q968 := (HeckeWeil.Money.stepTL _ _ _
       (@HeckeWeil.Money.payLt 0 _ _ _ _ q363 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payRight 1 _ _ _ q363 q961) q945) q967 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q965 q968) :) :);
       (HeckeWeil.Money.refuteLe _ _ q970 :)
     have q972 := HeckeWeil.Money.NormLemma.ticomm q368 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q973 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q974 := HeckeWeil.Money.DB.rpPos _ q368 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q975 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q368)
     have q976 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q975
     have q977 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q976
     have q978 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q14) q977
     have q979 := HeckeWeil.Money.Translate.yes _ _ q978 (Param.r_eq u)
     have q980 := HeckeWeil.Money.stepTL _ _ _ q974 (HeckeWeil.Money.flipEq _ _ q979)
     have q981 := HeckeWeil.Money.DB.logPosLe _ _ q980 (HeckeWeil.Money.weakenEq _ _ q979)
     have q982 := HeckeWeil.Money.protectCut _ q971 (HeckeWeil.Money.DB.mulScale 99 0 q15) (HeckeWeil.Money.DB.rpLog _ _ _ q972 q973) (HeckeWeil.Money.Translate.yes _ _ q753 hs) (HeckeWeil.Money.DB.evenPos _ 1000 q749) q981
     have q983 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q982)
     have q984 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q928 q933) q938 q983
     have q985 := HeckeWeil.Money.payLeaf 8158439767470960002889 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q986 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1756846079999808344064 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q985
     have q987 := HeckeWeil.Money.payRight _ _ _ q541 _ (HeckeWeil.Money.payRight _ _ _ q289 _ q986)
     have q988 := HeckeWeil.Money.payLeft _ _ _ q926 _ (HeckeWeil.Money.payLeft _ _ _ q799 _ q987)
     let q989 := HeckeWeil.Money.scale 3513692159999616688128 q370
     let q990 := q740 + (HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000009915285847428178138953 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) + (q989 + HeckeWeil.Money.scale 0 q371))
     let q991 := q894 + (q990 + q662)
     let q992 := q289 + (HeckeWeil.Money.scale 1756846079999808344064
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8158439767470960002889 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let q993 := q541 + q992 + q799 + q926 + q991
     have q994 := HeckeWeil.Money.payScale 2534399999999723520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q993 (q927 + q991) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ q991 _ q988)
     have q995 := HeckeWeil.Money.payLeaf 0 17568460799998083440640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q996 := HeckeWeil.Money.payLeft _ _ _ q992 _ (HeckeWeil.Money.payLeft _ _ _ q383 _ q995)
     have q997 := HeckeWeil.Money.payLeft _ _ _ q926 _ (HeckeWeil.Money.payLeft _ _ _ q799 _ q996)
     let q998 := q384 + q992 + q799 + q926 + q991
     have q999 := HeckeWeil.Money.payScale 2534399999999723520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q993 q998 1 (HeckeWeil.Money.payLeft _ _ _ q991 _ q997)
     have q1000 := HeckeWeil.Money.payLt _ _ _ _ _ _ q994 q999 HeckeWeil.Money.LogConst.upper
     have q1001 := HeckeWeil.Money.payLeaf 21295104000 8158439767449664898889 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1002 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1756846079999808344064 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1001
     have q1003 := HeckeWeil.Money.payRight _ _ _ q384 _ (HeckeWeil.Money.payRight _ _ _ q289 _ q1002)
     have q1004 := HeckeWeil.Money.payLeft _ _ _ q926 _ (HeckeWeil.Money.payLeft _ _ _ q799 _ q1003)
     let q1005 := q384 + (q289 + (HeckeWeil.Money.scale 1756846079999808344064
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 21295104000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
     let q1006 := q1005 + q799 + q926
     let q1007 := q1006 + q991
     have q1008 := HeckeWeil.Money.payScale 428917499997353709 19021 q1007 q998 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q991 _ q1004)
     have q1009 := HeckeWeil.Money.payLeaf 10647552000 1756846079989160792064 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q1010 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q1009
     have q1011 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 63 0)) + HeckeWeil.Money.scale 1756846079999808344064 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1010
     have q1012 := HeckeWeil.Money.payRight _ _ _ q990 _ (HeckeWeil.Money.payRight _ _ _ q558 _ q1011)
     have q1013 := HeckeWeil.Money.payRight _ _ _ q1006 _ (HeckeWeil.Money.payRight _ _ _ q894 _ q1012)
     let q1014 := q894 + (q990 + q559)
     have q1015 := HeckeWeil.Money.payScale 428917499997353709 4096 q1007 (q1006 + q1014) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q1013
     have q1016 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
     have q1017 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1008 q1015 q1016
     have q1018 := HeckeWeil.Money.payLeaf 3549184000 3549184000 q297
     have q1019 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 191655936 q295) _ q1018
     have q1020 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927435084851017 (Real.log 1)) _ q1019
     have q1021 := HeckeWeil.Money.payRight _ _ _ q1005 _ (HeckeWeil.Money.payLeft _ _ _ q305 _ q1020)
     have q1022 := HeckeWeil.Money.payLeft _ _ _ q1014 _ (HeckeWeil.Money.payLeft _ _ _ q926 _ q1021)
     have q1023 := HeckeWeil.Money.payLeft _ _ _ q925 _ (@HeckeWeil.Money.payRight 3549184000 q706 _ q759 q314 (@HeckeWeil.Money.payRight 3549184000 q670 _ q313 q314 (@HeckeWeil.Money.payLeft 3549184000 _ q315 _ q314
       (HeckeWeil.Money.payLeaf 0 3549184000 q314))))
     let q1024 := HeckeWeil.Money.scale 191655936 q295 + q298
     let q1025 := q1005 + (HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927435084851017 (Real.log 1) + q1024 + q305)
     have q1026 := HeckeWeil.Money.payLeft _ _ _ q1014 _ (HeckeWeil.Money.payRight _ _ _ q1025 _ q1023)
     have q1030 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000009915285847428178138953 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 1756846079999808344064 _ _ q989 q371 q929)
     have q1031 := HeckeWeil.Money.payLeft _ _ _ q530 _ (HeckeWeil.Money.payRight _ _ _ q740 _ q1030)
     let q1032 := q759 + (q313 + (q315 + HeckeWeil.Money.scale 7098368000 (Real.log (Nat.cast m)))) + q925
     let q1033 := q1025 + q1032
     have q1034 := HeckeWeil.Money.payRight _ _ _ q1033 _ (HeckeWeil.Money.payRight _ _ _ q894 _ q1031)
     have q1035 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
       (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q1036 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q1035
     have q1037 := HeckeWeil.Money.NormLemma.tr _ _ _ q1036 (@HeckeWeil.Money.NormLemma.ti1' _)
     have q1038 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q1037
     have q1039 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q1038) (HeckeWeil.Money.NormLemma.rr q368)
     have q1040 := HeckeWeil.Money.Translate.yes _ _ q1039 (Param.t_big u)
     have q1041 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q1040
     have q1042 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1756846079999808344064 _ q1014 _ _ (@HeckeWeil.Money.payRight 1756846079999808344064 _ _ q894 _
       (@HeckeWeil.Money.payRight 1756846079999808344064 q530 q559 q990 _ q554))) q1034 q1041
     have q1043 := HeckeWeil.Money.payRight _ _ _ q844 _ (@HeckeWeil.Money.payRight 1756846079996450816000 q347 _ q852 _ (@HeckeWeil.Money.payRight 1756846079996450816000 _ _ _ _
       (@HeckeWeil.Money.payLeaf 1756846080000000000000 1756846079996450816000 _)))
     let q1044 := q989 + HeckeWeil.Money.scale 1756846079999808344064 q371
     let q1045 := HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000009915285847428178138953 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1044
     let q1046 := q740 + q1045 + q530
     have q1047 := HeckeWeil.Money.payLeft _ _ _ q1046 _ (HeckeWeil.Money.payLeft _ _ _ q893 _ q1043)
     have q1048 := HeckeWeil.Money.payLeaf 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927435084851017 1756846079996450816000 (Real.log 1)
     have q1049 := HeckeWeil.Money.payLeft _ _ _ q305 _ (HeckeWeil.Money.payLeft _ _ _ q1024 _ q1048)
     have q1050 := HeckeWeil.Money.payLeft _ _ _ q1032 _ (HeckeWeil.Money.payRight _ _ _ q1005 _ q1049)
     let q1051 := q844 + (q852 + q347)
     have q1052 := HeckeWeil.Money.payLeft _ _ _ (q1051 + q893 + q1046) _ q1050
     have q1053 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1033 _ q1047) q1052 (HeckeWeil.Money.DB.logPosLe _ _ hR' hR)
     have q1054 := HeckeWeil.Money.payLeaf 2635269120000000000000 2635269119996450816000 (Real.log ε)
     have q1055 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 878423040000000000000 (Real.log q349)) _ (HeckeWeil.Money.payLeft _ _ _ q351 _ q1054)
     have q1056 := HeckeWeil.Money.payRight _ _ _ q1051 _ (HeckeWeil.Money.payLeft _ _ _ q857 _ q1055)
     have q1057 := HeckeWeil.Money.payRight _ _ _ (q1005 + (HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000013428978007431535667017
       (Real.log 1) + q1024 + q305) + q1032) _ (HeckeWeil.Money.payLeft _ _ _ q1046 _ q1056)
     have q1058 := HeckeWeil.Money.payLeaf 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000013428978007431535667017 2635269119996450816000 (Real.log 1)
     have q1059 := HeckeWeil.Money.payLeft _ _ _ q305 _ (HeckeWeil.Money.payLeft _ _ _ q1024 _ q1058)
     have q1060 := HeckeWeil.Money.payLeft _ _ _ q1032 _ (HeckeWeil.Money.payRight _ _ _ q1005 _ q1059)
     have q1061 := HeckeWeil.Money.payLeft _ _ _ (q1051 + (q353 + q857) + q1046) _ q1060
     have q1062 := HeckeWeil.Money.payLt _ _ _ _ _ _ q1057 q1061 (HeckeWeil.Money.DB.logPosLt _ _ he he')
     have q1063 := HeckeWeil.Money.stepLT _ _ _ q1042 (HeckeWeil.Money.stepLT _ _ _ q1053 q1062)
     have q1064 := HeckeWeil.Money.payLeaf 3549184000 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999 * q270))
     have q1065 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ q1064
     have q1066 := HeckeWeil.Money.payRight _ _ _ q353 _ (HeckeWeil.Money.payRight _ _ _ q856 _ q1065)
     have q1067 := HeckeWeil.Money.payLeft _ _ _ q1046 _ (HeckeWeil.Money.payRight _ _ _ q1051 _ q1066)
     let q1068 := q1005 + (HeckeWeil.Money.scale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000016064247127427986483017 (Real.log 1) + q1024 + q305)
     have q1069 := HeckeWeil.Money.payRight _ _ _ (q1068 + q1032) _ q1067
     let q1070 := q353 + (q856 + q359)
     let q1071 := q1051 + q1070
     let q1072 := q1071 + q1046
     have q1073 := HeckeWeil.Money.payLeft _ _ _ q1072 _ (@HeckeWeil.Money.payRight 3549184000 q1032 _ q1068 _ (@HeckeWeil.Money.payLeft 3549184000 _ _ q925 _ (@HeckeWeil.Money.payLeft 3549184000 q759 q311 _ _
       (HeckeWeil.Money.payLeft _ _ _ q310 _ q763))))
     have q1074 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1069 q1073 (HeckeWeil.Money.DB.logPosLe _ _ q271 q283)
     have q1075 := HeckeWeil.Money.payLeft _ _ _ q925 _ (@HeckeWeil.Money.payRight 3549184000 q316 _ q311 _ (@HeckeWeil.Money.payRight 3549184000 _ _ q313 _ (@HeckeWeil.Money.payRight 3549184000 _ _ q315 _ q665)))
     have q1076 := HeckeWeil.Money.payLeft _ _ _ q1072 _ (HeckeWeil.Money.payRight _ _ _ q1068 _ q1075)
     have q1077 := HeckeWeil.Money.payLeft _ _ _ q1045 _ (@HeckeWeil.Money.payRight 3549184000 _ _ q501 q365 (@HeckeWeil.Money.payRight 3549184000 q518 q366 q739 q365 (@HeckeWeil.Money.payLeaf 0 3549184000 q365)))
     have q1078 := HeckeWeil.Money.payRight _ _ _ q1071 _ (HeckeWeil.Money.payLeft _ _ _ q530 _ q1077)
     let q1079 := q1068 + (q317 + q925)
     have q1085 := fun (q1080 : 0 < q242) (q1081 : 0 ≤ q235) => have q1084 := (fun (q1082 : @LE.le ℝ _ (Nat.cast m) 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q1082 q1081) q1080 :);
       (HeckeWeil.Money.refuteLe _ _ q1084 :)
     have q1087 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 17)
     have q1088 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 17
     have q1089 := HeckeWeil.Money.NormLemma.qp_pow 9 0 18 999999999999999999 0 rfl
     have q1090 := HeckeWeil.Money.NormLemma.tr _ _ _ q1087 (HeckeWeil.Money.NormLemma.tr _ _ _ q1088 q1089)
     have q1091 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 18) q1090
     have q1092 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q1091
     have q1093 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999999999999999 0)
     have q1094 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 18) (HeckeWeil.Money.NormLemma.tr _ _ _ q1092 q1093)
     have q1095 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1094 (HeckeWeil.Money.NormLemma.tr _ _ _ q173 q174)
     have q1096 := HeckeWeil.Money.NormLemma.tr _ _ _ q1095 (@HeckeWeil.Money.NormLemma.tr _ _ q288 (@HeckeWeil.Money.NormLemma.tiass' _ _ q15) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q15 q15
       (@HeckeWeil.Money.NormLemma.qp_mul 999999999999999999 0 99 0 99999999999999999999 0 rfl) (HeckeWeil.Money.NormLemma.rr q15)))
     have q1097 := HeckeWeil.Money.Translate.r_le _ (mMax u) _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast m)) (HeckeWeil.Money.NormLemma.co Real.exp _ _ q1096)
     have q1100 := HeckeWeil.Money.payLeft _ _ _ q1070 _ (@HeckeWeil.Money.payRight 878423040000000000000 q348 _ q844 q344 (@HeckeWeil.Money.payLeft 878423040000000000000 q345 q852 q347 q344
       (@HeckeWeil.Money.payLeaf 878423040000000000000 878423040000000000000 q344)))
     let q1101 := q501 + (q739 + q366)
     let q1102 := q1101 + q1045 + q530
     have q1103 := HeckeWeil.Money.payRight _ _ _ q1079 _ (HeckeWeil.Money.payLeft _ _ _ q1102 _ q1100)
     have q1104 := HeckeWeil.Money.payLeaf 0 878423040000000000000 q355
     have q1105 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3549184000 (Real.log q270)) _ q1104
     have q1106 := HeckeWeil.Money.payRight _ _ _ q353 _ (HeckeWeil.Money.payLeft _ _ _ q359 _ q1105)
     let q1107 := q844 + q348
     have q1108 := HeckeWeil.Money.payLeft _ _ _ q1102 _ (HeckeWeil.Money.payRight _ _ _ q1107 _ q1106)
     have q1109 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1103 (HeckeWeil.Money.payRight _ _ _ q1079 _ q1108) (@HeckeWeil.Money.DB.logPosLe _ q354 (@HeckeWeil.Money.DB.Same.pos q338 _ (@HeckeWeil.Money.DB.scaleSame 99 0 q338) q821)
       (HeckeWeil.Money.Translate.yes _ _ q886 mesh))
     have q1111 := HeckeWeil.Money.payRight _ _ _ q908 _ (@HeckeWeil.Money.payRight 878423040000000000000 q837 _ q328 q329 (@HeckeWeil.Money.payLeft 878423040000000000000 q779 q330 q836 q329
       (@HeckeWeil.Money.payLeaf 0 878423040000000000000 q329)))
     have q1112 := HeckeWeil.Money.payRight _ _ _ q1068 _ (HeckeWeil.Money.payRight _ _ _ q317 _ q1111)
     let q1113 := q1107 + q361
     have q1114 := HeckeWeil.Money.payLeft _ _ _ (q1113 + q1102) _ q1112
     have q1118 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Nat.cast k) + HeckeWeil.Money.scale 1 q2) _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast j))
     have q1119 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q2) _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast k))
     have q1120 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast j)) _ q1119
     have q1122 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast k)) _ (HeckeWeil.Money.payLeaf 1 1 q2)
     have q1123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Nat.cast j)) _ q1122
     have q1124 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast k) + HeckeWeil.Money.scale 1 q2) _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast j))
     have q1129 := fun (q1115 : q2 = q2) (q1116 : @LE.le ℝ _ 0 (Nat.cast k)) => have q1121 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1118 q1120) (@HeckeWeil.Money.payRight 1 _ _ _ q2
       (@HeckeWeil.Money.payRight 1 _ _ _ q2 (@HeckeWeil.Money.payLeaf 1 1 q2))) (HeckeWeil.Money.flipEq _ _ q1115) :); have q1128 := (fun (q1117 : q2 < Nat.cast j) => have q1125 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1123 q1124 q1117 :);
       have q1126 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (HeckeWeil.Money.payLeaf 0 1
       (Nat.cast k)))) q1116) q1125 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1121 q1126) :) :); (HeckeWeil.Money.refuteLt _ _ q1128 :)
     have q1130 := HeckeWeil.Money.protectCut _ q1129 (HeckeWeil.Money.NormLemma.rr q2) q786
     have q1131 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right (Nat.cast j)) _ _ _ (HeckeWeil.Money.Bridge.right q2) (HeckeWeil.Money.Translate.yes _ _ q785 hj) q1130
     have q1132 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 878423040000000000000 _ q1079 _ q324 (@HeckeWeil.Money.payRight 878423040000000000000 _ _ q1068 q324
       (@HeckeWeil.Money.payRight 878423040000000000000 _ q925 q317 q324 q909))) q1114 q1131
     have q1133 := HeckeWeil.Money.payLeft _ _ _ q530 _ (@HeckeWeil.Money.payRight 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000009915285847428178138953 _ q1045 q1101 _
       (@HeckeWeil.Money.payLeft 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000009915285847428178138953 _ _ q1044 _
       (@HeckeWeil.Money.payLeaf 0 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000009915285847428178138953 _)))
     let q1134 := q317 + (q908 + (q328 + (q330 + q836)))
     have q1135 := HeckeWeil.Money.payRight _ _ _ (q1068 + q1134) _ (HeckeWeil.Money.payRight _ _ _ q1113 _ q1133)
     have q1136 := HeckeWeil.Money.payLeaf 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000016064247127427986483017 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000009915285847428178138953
       (Real.log 1)
     have q1137 := HeckeWeil.Money.payLeft _ _ _ q305 _ (HeckeWeil.Money.payLeft _ _ _ q1024 _ q1136)
     have q1138 := HeckeWeil.Money.payLeft _ _ _ q1134 _ (HeckeWeil.Money.payRight _ _ _ q1005 _ q1137)
     have q1139 := HeckeWeil.Money.payLeft _ _ _ (q1113 + (q1101 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1044) + q530)) _ q1138
     have q1140 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1146 := fun (q1141 : 0 < q369) (q1142 : 0 ≤ q368) => have q1145 := (fun (q1143 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q1143 q1142) q1141 :);
       (HeckeWeil.Money.refuteLe _ _ q1145 :)
     have q1147 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q368)
     have q1156 := fun (q1148 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1149 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q1151 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
       (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q1148 :);
       have q1152 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
       (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q1149 :); have q1155 := (fun (q1150 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q1153 := (HeckeWeil.Money.stepTL _ _ _ q1152
       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q1150) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q1151 q1153) :) :); (HeckeWeil.Money.refuteLe _ _ q1155 :)
     have q1157 := HeckeWeil.Money.protectCut _ q1156 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q1158 := HeckeWeil.Money.Bridge.cmpLt _ _ _ q1140 _ _ _ (HeckeWeil.Money.Bridge.right 1) (HeckeWeil.Money.protectCut _ q1146 q982 q1147) q1157
     have q1159 := HeckeWeil.Money.payLt _ _ _ _ _ _ q1135 q1139 q1158
     have q1160 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1756846079999808344064 q371) _ q934
     have q1161 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1160
     have q1162 := HeckeWeil.Money.payLeft _ _ _ q530 _ (HeckeWeil.Money.payRight _ _ _ q1101 _ q1161)
     have q1163 := HeckeWeil.Money.payRight _ _ _ (q1005 + (HeckeWeil.Money.scale 50687999999994470400000000000000000000000000000000000000000000000000000000000000000000000000000000025979532974856164621970
       (Real.log 1) + q1024 + q305) + q1134) _ (HeckeWeil.Money.payRight _ _ _ q1113 _ q1162)
     have q1164 := HeckeWeil.Money.payLeaf 191655936 1756846079999808344064 q295
     have q1165 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 50687999999994470400000000000000000000000000000000000000000000000000000000000000000000000000000000025979532974856164621970 (Real.log 1)) _
       (HeckeWeil.Money.payLeft _ _ _ q298 _ q1164)
     have q1166 := HeckeWeil.Money.payRight _ _ _ q1005 _ (HeckeWeil.Money.payLeft _ _ _ q305 _ q1165)
     let q1167 := q1113 + (q1101 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q372) + q530)
     have q1168 := HeckeWeil.Money.payLeft _ _ _ q1167 _ (HeckeWeil.Money.payLeft _ _ _ q1134 _ q1166)
     have q1172 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q943) _ (HeckeWeil.Money.payLeaf 0 1 q369)
     have q1173 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q15) _ q1172
     have q1174 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q369) _ (HeckeWeil.Money.payLeaf 1 1 q943)
     have q1175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q15) _ q1174
     have q1180 := fun (q1169 : q943 = q369) (q1170 : q943 ≤ q15) => have q1176 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1173 q1175 (HeckeWeil.Money.flipEq _ _ q1169) :); have q1179 := (fun (q1171 : q15 < q369) =>
       have q1177 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q943 q15 q1175 (@HeckeWeil.Money.payLeft 1 _ _ _ q15 (@HeckeWeil.Money.payLeaf 1 1 q15)) q1170) (@HeckeWeil.Money.payLt 0 _ _ _ q15 q369
       (@HeckeWeil.Money.payLeft 1 _ _ _ q15 (@HeckeWeil.Money.payLeaf 1 1 q15)) q1173 q1171) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1176 q1177) :) :); (HeckeWeil.Money.refuteLt _ _ q1179 :)
     have q1181 := HeckeWeil.Money.DB.logPosLe _ _ q974 (HeckeWeil.Money.flipEq _ _ q979)
     have q1182 := HeckeWeil.Money.protectCut _ q1180 (HeckeWeil.Money.DB.rpLog _ _ _ q972 q973) q1181
     have q1183 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q369) _ _ _ (HeckeWeil.Money.Bridge.right q15) q982 q1182
     have q1184 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1163 q1168 q1183
     have q1185 := HeckeWeil.Money.stepLT _ _ _ q1132 (HeckeWeil.Money.stepTL _ _ _ q1159 q1184)
     have q1186 := HeckeWeil.Money.payLeaf 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000014307401047428178138953 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927427986483017
       (Real.log 1)
     have q1187 := HeckeWeil.Money.payLeft _ _ _ (q296 + q298) _ q1186
     have q1188 := HeckeWeil.Money.payRight _ _ _ q1005 _ (HeckeWeil.Money.payLeft _ _ _ q305 _ q1187)
     have q1189 := HeckeWeil.Money.payLeft _ _ _ q1167 _ (HeckeWeil.Money.payLeft _ _ _ q1134 _ q1188)
     have q1190 := HeckeWeil.Money.payLeaf 21295104000 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927427986483017 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1191 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1756846079999808344064 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1190
     have q1192 := HeckeWeil.Money.payRight _ _ _ q384 _ (HeckeWeil.Money.payRight _ _ _ q289 _ q1191)
     have q1193 := HeckeWeil.Money.payLeft _ _ _ q1134 _ (HeckeWeil.Money.payLeft _ _ _ q306 _ q1192)
     let q1194 := q386 + q1134
     have q1195 := HeckeWeil.Money.payScale 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927427986483017 1 (q1005 + q306 + q1134 + q1167) (q1194 + q1167) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1167 _ q1193)
     have q1196 := HeckeWeil.Money.payLeft _ _ _ q530 _ (@HeckeWeil.Money.payRight 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927427986483017 _ q373 q1101 _
       (@HeckeWeil.Money.payLeft 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927427986483017 _ _ q372 _
       (@HeckeWeil.Money.payLeaf 0 25343999999997235200000000000000000000000000000000000000000000000000000000000000000000000000000000011672131927427986483017 _)))
     have q1197 := HeckeWeil.Money.payRight _ _ _ q1194 _ (HeckeWeil.Money.payRight _ _ _ q1113 _ q1196)
     have q1203 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
     have q1207 := fun (q1198 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1199 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q1201 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q1198 :);
       have q1202 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _
       (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q1199 :); have q1206 := (fun (q1200 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
       have q1204 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q1203 q1200 :);
       have q1205 := (HeckeWeil.Money.stepTT _ _ _ q1201 (HeckeWeil.Money.stepTL _ _ _ q1202 q1204) :); (HeckeWeil.Money.crash _ q1205 :) :); (HeckeWeil.Money.refuteLe _ _ q1206 :)
     have q1208 := HeckeWeil.Money.protectCut _ q1207 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q1209 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q1140 1) HeckeWeil.Money.DB.onePos q1208
     have q1210 := HeckeWeil.Money.payLt _ _ _ _ _ _ q1189 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1195 q1197) q1209
     have q1211 := HeckeWeil.Money.payRight _ _ _ q908 _ (@HeckeWeil.Money.payRight 878423040000000000000 _ _ q328 q332 (@HeckeWeil.Money.payRight 878423040000000000000 q333 q836 q330 q332
       (@HeckeWeil.Money.payLeaf 878423040000000000000 878423040000000000000 q332)))
     have q1212 := HeckeWeil.Money.payRight _ _ _ q386 _ (HeckeWeil.Money.payRight _ _ _ q317 _ q1211)
     let q1213 := q1101 + q373
     let q1214 := q1213 + q530
     have q1215 := HeckeWeil.Money.payLeft _ _ _ (q1113 + q1214) _ q1212
     have q1216 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1756846080000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 878423040000000000000 q808 _ q340 q341
       (@HeckeWeil.Money.payLeaf 0 878423040000000000000 q341))
     have q1217 := HeckeWeil.Money.payLeft _ _ _ q361 _ (HeckeWeil.Money.payLeft _ _ _ q348 _ q1216)
     have q1218 := HeckeWeil.Money.payRight _ _ _ (q386 + (q317 + (q908 + q334))) _ (HeckeWeil.Money.payLeft _ _ _ q1214 _ q1217)
     have q1219 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q325) q793
     have q1223 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q331 + HeckeWeil.Money.scale 1 q337) _ (HeckeWeil.Money.payLeaf 0 1 τ)
     have q1224 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q337) _ (HeckeWeil.Money.payLeaf 0 1 q331)
     have q1225 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 τ) _ q1224
     have q1231 := fun (q1220 : q337 = q337) (q1221 : 0 < τ) => have q1226 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1223 q1225) (@HeckeWeil.Money.payRight 1 _ _ _ q337
       (@HeckeWeil.Money.payRight 1 _ _ _ q337 (@HeckeWeil.Money.payLeaf 1 1 q337))) (HeckeWeil.Money.flipEq _ _ q1220) :); have q1230 := (fun (q1222 : q337 < q331) => have q1227 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 1 _ _ _ q337 (@HeckeWeil.Money.payRight 1 _ _ _ q337 (@HeckeWeil.Money.payLeaf 1 1 q337))) q1225 q1222 :); have q1228 := (HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ τ
       (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 _ _ _ τ (HeckeWeil.Money.payLeaf 0 1 τ)) q1221) q1227 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1226 q1228) :) :); (HeckeWeil.Money.refuteLt _ _ q1230 :)
     have q1232 := HeckeWeil.Money.protectCut _ q1231 (HeckeWeil.Money.NormLemma.rr q337) ht
     have q1233 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q331) _ _ _ (HeckeWeil.Money.Bridge.right q337) q1219 q1232
     have q1234 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1215 q1218 q1233
     have q1235 := HeckeWeil.Money.payRight _ _ _ q386 _ (@HeckeWeil.Money.payRight 1756846080000000000000 q335 _ q317 q320 (@HeckeWeil.Money.payLeft 1756846080000000000000 _ q908 q334 q320
       (@HeckeWeil.Money.payRight 1756846080000000000000 q323 q455 _ q320 (HeckeWeil.Money.payLeft _ _ _ q322 _ q450))))
     have q1236 := HeckeWeil.Money.payLeft _ _ _ (q362 + q1214) _ q1235
     have q1242 := fun (q1237 : 0 < q318) (q1238 : @LE.le ℝ _ 0 (Nat.cast d)) => have q1241 := (fun (q1239 : @LE.le ℝ _ (Nat.cast d) 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 1 q1238 q1239) q1237 :);
       (HeckeWeil.Money.refuteLe _ _ q1241 :)
     have q1248 := fun (q1243 : 0 < q321) (q1244 : @LE.le ℝ _ 0 (Nat.cast j)) => have q1247 := (fun (q1245 : q318 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q1245 q1244) q1243 :);
       (HeckeWeil.Money.refuteLe _ _ q1247 :)
     have q1249 := HeckeWeil.Money.protectCut _ q1248 (HeckeWeil.Money.protectCut _ q917 q903 q918) q812
     have q1250 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast d))
     have q1254 := HeckeWeil.Money.payLeaf 0 1 (Nat.cast (Param.D u))
     have q1255 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q374) _ q1254
     have q1256 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast d)) _ q1255
     have q1257 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Nat.cast (Param.D u))) _ (HeckeWeil.Money.payLeaf 1 1 q374)
     have q1258 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast d)) _ q1257
     have q1263 := fun (q1251 : Nat.cast (Param.D u) = q374) (q1252 : LE.le (α := ℝ) (Nat.cast d) (Nat.cast (Param.D u))) => have q1259 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1256 q1258 (HeckeWeil.Money.weakenEq _ _ q1251) :);
       have q1262 := (fun (q1253 : q374 < Nat.cast d) => have q1260 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ q374 _ q1258 (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)) q1253)
       (@HeckeWeil.Money.payLe 1 _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)) q1256 q1252) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1259 q1260) :) :);
       (HeckeWeil.Money.refuteLt _ _ q1262 :)
     have q1264 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.D u))
     have q1265 := HeckeWeil.Money.Translate.rpowN (Param.X u) (100 * Param.B)
     have q1266 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 100 * Nat.cast 200000000) _ (HeckeWeil.Money.Translate.nmul 100 Param.B) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
       (HeckeWeil.Money.NormLemma.qp_nat 99) (@HeckeWeil.Money.NormLemma.qp_nat 199999999)) (@HeckeWeil.Money.NormLemma.qp_mul 99 0 199999999 0 19999999999 0 rfl))
     have q1267 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q14) q1266
     have q1268 := HeckeWeil.Money.NormLemma.tr _ _ _ q1267 (HeckeWeil.Money.NormLemma.rpnat q14 19999999999)
     have q1269 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q14 (Nat.cast (OfNat.ofNat (nat_lit 100) * Param.B))) _ q1265 q1268
     have q1270 := HeckeWeil.Money.Translate.r_eq _ _ _ _ q1264 q1269
     have q1271 := HeckeWeil.Money.Translate.yes _ _ q1270 (Param.D_real u)
     have q1272 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast d)) q1264
     have q1273 := HeckeWeil.Money.protectCut _ q1263 q1271 (HeckeWeil.Money.Translate.yes _ _ q1272 hd)
     have q1274 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right (Nat.cast d)) _ _ _ (HeckeWeil.Money.Bridge.right q374) (HeckeWeil.Money.protectCut _ q1242 q1249 q1250) q1273
     have q1275 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1236 (@HeckeWeil.Money.payRight 1756846080000000000000 _ _ q387 q375 (@HeckeWeil.Money.payRight 1756846080000000000000 q1214 _ q362 q375
       (@HeckeWeil.Money.payRight 1756846080000000000000 q530 q376 q1213 q375 q524))) q1274
     have q1276 := HeckeWeil.Money.payRight _ _ _ q362 _ (@HeckeWeil.Money.payLeft 191655936 _ q1213 q376 _ (@HeckeWeil.Money.payLeft 191655936 _ q1101 q373 _ (@HeckeWeil.Money.payLeft 191655936 _ q501 _ _ q495)))
     have q1277 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 191655936 (Real.log q363)) _ (@HeckeWeil.Money.payLeft 191655936 q739 q364 q366 _ (@HeckeWeil.Money.payLeaf 0 191655936 _))
     have q1278 := HeckeWeil.Money.payLeft _ _ _ q376 _ (HeckeWeil.Money.payLeft _ _ _ q373 _ q1277)
     have q1279 := HeckeWeil.Money.payRight _ _ _ q387 _ (HeckeWeil.Money.payRight _ _ _ q362 _ q1278)
     have q1280 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 1000 q749) (HeckeWeil.Money.Translate.yes _ _ q753 hs)
     have q1281 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q387 _ q1276) q1279 q1280
     have q1282 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q1210 q1234) (HeckeWeil.Money.stepLL _ _ _ q1275 q1281)
     have q1285 := fun (q286 : ¬q5 ≤ q287) => have q685 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q684 q286) :); have q686 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.relax _ _ (@Real.exp_pos q292)) q685 :);
       have q687 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q686) :); have q688 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q664 _ q661) q673 q687 :);
       have q720 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q719 q686 q266) :); have q721 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 3549184000 _ q695 _ q312 q672) q713
       (HeckeWeil.Money.weakenEq _ _ q720) :); have q732 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q688 q705) (HeckeWeil.Money.stepLL _ _ _ q721 q731) :); have q733 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ q563 q608) (HeckeWeil.Money.stepLL _ _ _ q658 q732) :); have q1027 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1022 q1026 (@HeckeWeil.Money.DB.logPosLt _ q242 (@Real.exp_pos q292) q685) :);
       have q1028 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q984 q1000) (HeckeWeil.Money.stepLT _ _ _ q1017 q1027) :); have q1029 := (HeckeWeil.Money.stepLT _ _ _ q850 (HeckeWeil.Money.stepLT _ _ _ q921 q1028) :);
       have q1086 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ q719 q686 q266) :); have q1098 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.protectCut _ q1085 q686 q1086)
       (HeckeWeil.Money.Translate.yes _ _ q1097 hm) :); have q1099 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1076 (HeckeWeil.Money.payRight _ _ _ q1079 _ q1078) q1098 :); have q1110 := (HeckeWeil.Money.stepLL _ _ _ q1074
       (HeckeWeil.Money.stepLL _ _ _ q1099 q1109) :); have q1283 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q1063 q1110) (HeckeWeil.Money.stepTT _ _ _ q1185 q1282) :); have q1284 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.stepLL _ _ _ q538 q733) (HeckeWeil.Money.stepTT _ _ _ q1029 q1283) :); (HeckeWeil.Money.crash _ q1284 :)
     have q1286 := And.intro (byContradiction q285) (byContradiction q1285)
     have q1287 := @pow_nonneg _ _ _ _ Real.instZeroLEOneClass q216 (And.left q1286) (j + k + j)
     have q1290 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6 q32) _ (HeckeWeil.Money.payLeaf 3 3 q31)
     have q1291 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q30) _ q1290
     have q1292 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q29 _ q1291)
     let q1293 := q154 + HeckeWeil.Money.scale 2000000000 q42
     let q1294 := q74 + q1293
     let q1295 := q145 + q1294 + q207
     have q1296 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3 q31 + HeckeWeil.Money.scale 6 q32) _ (HeckeWeil.Money.payLeaf 0 3 q30)
     have q1297 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q29 _ q1296)
     have q1298 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1295 _ q1292) (HeckeWeil.Money.payLeft _ _ _ q1295 _ q1297) (HeckeWeil.Money.DB.floorA q30)
     have q1299 := HeckeWeil.Money.payRight _ _ _ q103 _ (@HeckeWeil.Money.payRight 3 q33 _ q29 q32 (@HeckeWeil.Money.payRight 3 _ _ _ q32 (@HeckeWeil.Money.payRight 3 _ _ _ q32 (HeckeWeil.Money.payLeaf 3 3 q32))))
     have q1300 := HeckeWeil.Money.payLeft _ _ _ q207 _ (@HeckeWeil.Money.payLeft 3 q145 _ q1294 q35 (@HeckeWeil.Money.payLeft 3 q136 _ q37 q35 (@HeckeWeil.Money.payLeaf 0 3 q35)))
     have q1301 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1295 _ q1299) (HeckeWeil.Money.payRight _ _ _ q108 _ q1300) (HeckeWeil.Money.DB.maxA q32 0)
     have q1303 := HeckeWeil.Money.payLeft _ _ _ q207 _ (@HeckeWeil.Money.payLeft 999999997 _ q38 q1294 q35 (@HeckeWeil.Money.payLeft 999999997 _ _ q37 q35 (@HeckeWeil.Money.payLeaf 3 999999997 q35)))
     have q1304 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 999999997 _) (HeckeWeil.Money.payRight _ _ _ q108 _ q1303) (HeckeWeil.Money.DB.maxB q32 0)
     have q1305 := HeckeWeil.Money.payLeaf 1000000000 2999999999999999999999000000000 τ
     have q1306 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1000000000 (-τ)) _ q1305
     have q1307 := HeckeWeil.Money.payRight _ _ _ q20 _ (HeckeWeil.Money.payRight _ _ _ q24 _ q1306)
     have q1308 := HeckeWeil.Money.payLeft _ _ _ (q38 + q1294 + q207) _ (HeckeWeil.Money.payLeft _ _ _ q34 _ q1307)
     have q1309 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 2999999999999999999999000000000 _) q1308 ht
     let q1310 := q20 + (q24 + (HeckeWeil.Money.scale 3000000000000000000000000000000 τ + HeckeWeil.Money.scale 1000000000 (-τ))) + q34
     have q1311 := HeckeWeil.Money.payRight _ _ _ q1310 _ (@HeckeWeil.Money.payLeft 1000000000 _ _ q207 _ (@HeckeWeil.Money.payRight 1000000000 _ q1294 q38 _ (@HeckeWeil.Money.payLeft 1000000000 _ q74 q1293 _ q66)))
     have q1312 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2000000000 q51) _ (@HeckeWeil.Money.payLeft 1000000000 _ q55 q138 q54 (@HeckeWeil.Money.payLeaf 0 1000000000 q54))
     let q1313 := q38 + (HeckeWeil.Money.scale 1000000000 (Real.log (Real.exp (-τ))) + q1293)
     have q1314 := HeckeWeil.Money.payRight _ _ _ q1313 _ (HeckeWeil.Money.payRight _ _ _ q206 _ q1312)
     have q1318 := HeckeWeil.Money.payRight _ _ _ q1313 _ (@HeckeWeil.Money.payRight 1000000000 q139 _ q206 q51 (@HeckeWeil.Money.payLeft 1000000000 q52 _ _ q51 (@HeckeWeil.Money.payLeaf 1000000000 1000000000 q51)))
     have q1319 := HeckeWeil.Money.payLeaf 1000000000 1000000000 q40
     have q1320 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2000000000 q42) _ q1319
     have q1321 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1000000000 (Real.log (Real.exp (-τ)))) _ q1320
     let q1322 := q206 + q139
     have q1323 := HeckeWeil.Money.payLeft _ _ _ q1322 _ (HeckeWeil.Money.payRight _ _ _ q38 _ q1321)
     have q1329 := fun (q1324 : 0 < q48) (q1325 : 0 ≤ q46) => have q1328 := (fun (q1326 : q9 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q1326 q1325) q1324 :); (HeckeWeil.Money.refuteLe _ _ q1328 :)
     let q1332 := Focus.s F ^ 10
     let q1333 := Focus.s F ^ 20
     let q1334 := q1333⁻¹
     let q1335 := F.b ^ 2
     let q1336 := q1334 * q1335
     let q1337 := q1332 * q1336
     have q1342 := fun (q1331 : q1337 < 0) (q1338 : 0 ≤ q1332) => have q1341 := (fun (q1339 : 0 ≤ q1336) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q1338 q1339) q1331 :); (HeckeWeil.Money.refuteLe _ _ q1341 :)
     let q1344 := q1335⁻¹
     let q1345 := q1344 * q1337
     have q1350 := fun (q1343 : q1345 < 0) (q1346 : 0 ≤ q1344) => have q1349 := (fun (q1347 : 0 ≤ q1337) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q1346 q1347) q1343 :); (HeckeWeil.Money.refuteLe _ _ q1349 :)
     have q1351 := HeckeWeil.Money.Translate.rdiv (F.b ^ 2 :) (Focus.s F ^ 20 :)
     have q1352 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr F.b) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have q1353 := HeckeWeil.Money.NormLemma.tr _ _ _ q1352 (HeckeWeil.Money.NormLemma.rpnat F.b 1)
     have q1354 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN F.b 2) q1353
     have q1355 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Focus.s F)) (HeckeWeil.Money.NormLemma.qp_nat 19)
     have q1356 := HeckeWeil.Money.NormLemma.tr _ _ _ q1355 (HeckeWeil.Money.NormLemma.rpnat (Focus.s F) 19)
     have q1357 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Focus.s F) 20) q1356
     have q1358 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1354 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1357)
     have q1359 := HeckeWeil.Money.NormLemma.tr _ _ _ q1358 (HeckeWeil.Money.NormLemma.ticomm q1335 q1334)
     have q1360 := HeckeWeil.Money.Translate.rdiv (Focus.s F ^ 10 :) (F.b ^ 2 :)
     have q1361 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Focus.s F)) (HeckeWeil.Money.NormLemma.qp_nat 9)
     have q1362 := HeckeWeil.Money.NormLemma.tr _ _ _ q1361 (HeckeWeil.Money.NormLemma.rpnat (Focus.s F) 9)
     have q1363 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Focus.s F) 10) q1362
     have q1364 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1363 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1354)
     have q1365 := HeckeWeil.Money.NormLemma.tr _ _ _ q1364 (HeckeWeil.Money.NormLemma.ticomm q1332 q1344)
     have q1366 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q1351 q1359) (HeckeWeil.Money.NormLemma.tr _ _ _ q1360 q1365)
     have q1367 := HeckeWeil.Money.NormLemma.tr _ _ _ q1366 (@HeckeWeil.Money.NormLemma.tr _ _ q1345 (@HeckeWeil.Money.NormLemma.ticomm q1336 _) (@HeckeWeil.Money.NormLemma.tiass q1344 q1332 q1336))
     have q1368 := HeckeWeil.Money.Translate.r_le _ q7 _ _ (HeckeWeil.Money.NormLemma.rr 0) q1367
     have q1370 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q1335) (HeckeWeil.Money.DB.evenNN F.b 1)
     have q1372 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q1333) (HeckeWeil.Money.DB.evenNN (Focus.s F) 10)
     have q1373 := HeckeWeil.Money.DB.mulNN _ _ q1372 (HeckeWeil.Money.DB.evenNN F.b 1)
     have q1374 := fun (q1330 : ¬0 ≤ q7) => have q1369 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q1368 q1330) :); have q1371 := (HeckeWeil.Money.protectCut _ q1342 (HeckeWeil.Money.protectCut _ q1350 q1369 q1370)
       (HeckeWeil.Money.DB.evenNN (Focus.s F) 5) :); (HeckeWeil.Money.badPair _ _ q1371 q1373 :)
     let q1376 := HeckeWeil.Money.scale 1000 (Real.log q1333)
     let q1377 := HeckeWeil.Money.scale 20000 q300 + q1376
     let q1378 := HeckeWeil.Money.scale 1000 (Real.log q1336)
     let q1379 := HeckeWeil.Money.scale 1000 (Real.log q1334) + q1378
     let q1380 := HeckeWeil.Money.scale 1000 (Real.log q1337)
     let q1381 := Real.log q1345
     let q1382 := q1380 + HeckeWeil.Money.scale 1000 q1381
     let q1383 := q1379 + q1382
     let q1384 := HeckeWeil.Money.scale 1000 (Real.log q1332) + q1377 + q1383
     let q1385 := Real.log q1344
     let q1386 := HeckeWeil.Money.scale 1000 (Real.log q1335) + HeckeWeil.Money.scale 1000 q1385
     let q1387 := HeckeWeil.Money.scale 1000 (Real.log (Real.exp (-1))) + q1386
     have q1388 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1000 (-1) + HeckeWeil.Money.scale 59320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 41114692 1000 1)
     have q1389 := HeckeWeil.Money.payLeft _ _ _ q1384 _ (HeckeWeil.Money.payLeft _ _ _ q1387 _ q1388)
     have q1390 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 59320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 1000 1000 (-1))
     have q1391 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 41115692 1) _ q1390
     have q1392 := HeckeWeil.Money.payLeft _ _ _ q1384 _ (HeckeWeil.Money.payLeft _ _ _ q1387 _ q1391)
     have q1393 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr (-1))
     have q1394 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q1389) q1392 q1393
     have q1395 := HeckeWeil.Money.payLeaf 1000 1000 (Real.log (Real.exp (-1)))
     have q1396 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 41115692 1 + (HeckeWeil.Money.scale 1000 (-1) + HeckeWeil.Money.scale 59320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
       (HeckeWeil.Money.payLeft _ _ _ q1386 _ q1395)
     have q1397 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1392 (HeckeWeil.Money.payLeft _ _ _ q1384 _ q1396) (HeckeWeil.Money.flipEq _ _ (Real.log_exp (-1)))
     have q1398 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1000 (Real.log q1335)) _ (HeckeWeil.Money.payLeaf 0 1000 q1385)
     have q1399 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2000 (Real.log (Real.exp (-1)))) _ q1398
     have q1400 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 41115692 1 + (HeckeWeil.Money.scale 1000 (-1) + HeckeWeil.Money.scale 59320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1399
     have q1401 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q1385) _ (HeckeWeil.Money.payLeaf 0 1000 (Real.log q1335))
     have q1402 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2000 (Real.log (Real.exp (-1)))) _ q1401
     have q1403 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 41115692 1 + (HeckeWeil.Money.scale 1000 (-1) + HeckeWeil.Money.scale 59320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1402
     have q1404 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1384 _ q1403)
     have q1405 := HeckeWeil.Money.weakenEq _ _ (Real.log_inv q1335)
     have q1406 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1384 _ q1400) q1404 q1405
     have q1407 := HeckeWeil.Money.stepLL _ _ _ q1394 (HeckeWeil.Money.stepLL _ _ _ q1397 q1406)
     let q1408 := HeckeWeil.Money.scale 41115692 1 + (HeckeWeil.Money.scale 1000 (-1) + HeckeWeil.Money.scale 59320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 2000 (Real.log (Real.exp
       (-1))) + (HeckeWeil.Money.scale 0 (Real.log q1335) + HeckeWeil.Money.scale 0 q1385))
     have q1409 := HeckeWeil.Money.payLeft _ _ _ q1377 _ (HeckeWeil.Money.payLeaf 0 1000 (Real.log q1332))
     have q1410 := HeckeWeil.Money.payRight _ _ _ q1408 _ (HeckeWeil.Money.payLeft _ _ _ q1383 _ q1409)
     have q1411 := HeckeWeil.Money.payLeft _ _ _ q1376 _ (HeckeWeil.Money.payLeaf 20000 10000 q300)
     let q1412 := HeckeWeil.Money.scale 0 (Real.log q1332)
     have q1413 := HeckeWeil.Money.payLeft _ _ _ q1383 _ (HeckeWeil.Money.payRight _ _ _ q1412 _ q1411)
     let q1414 := q1408 + (q1412 + (HeckeWeil.Money.scale 30000 q300 + q1376) + q1383)
     have q1415 := HeckeWeil.Money.payScale 1000 10 (q1408 + (q1412 + q1377 + q1383)) q1414 q300 (HeckeWeil.Money.payRight _ _ _ q1408 _ q1413)
     have q1416 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog (Focus.s F) 10)
     have q1417 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1410 q1415 q1416
     have q1418 := HeckeWeil.Money.payLeft _ _ _ q1383 _ (@HeckeWeil.Money.payRight 20000 _ _ q1412 q300 (@HeckeWeil.Money.payLeft 20000 _ _ q1376 q300 (@HeckeWeil.Money.payLeaf 10000 20000 q300)))
     let q1419 := HeckeWeil.Money.scale 10000 q300 + q1376
     let q1420 := q1412 + q1419
     have q1421 := HeckeWeil.Money.payScale 1000 20 (q1408 + (q1420 + q1383)) q1414 q300 (HeckeWeil.Money.payRight _ _ _ q1408 _ q1418)
     have q1422 := HeckeWeil.Money.payLeft _ _ _ q1383 _ (@HeckeWeil.Money.payRight 1000 q1419 _ q1412 _ (@HeckeWeil.Money.payRight 1000 q1376 _ _ _ (@HeckeWeil.Money.payLeaf 1000 1000 _)))
     have q1423 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (Focus.s F) 20)
     have q1424 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1421 (HeckeWeil.Money.payRight _ _ _ q1408 _ q1422) q1423
     have q1425 := HeckeWeil.Money.payRight _ _ _ (q1412 + (HeckeWeil.Money.scale 10000 q300 + HeckeWeil.Money.scale 2000 (Real.log q1333))) _ (@HeckeWeil.Money.payLeft 1000 _ q1379 q1382 _ (@HeckeWeil.Money.payLeft 1000 _ _ q1378 _
       (@HeckeWeil.Money.payLeaf 0 1000 _)))
     let q1426 := HeckeWeil.Money.scale 0 (Real.log q1334) + q1378
     have q1427 := HeckeWeil.Money.payLeft _ _ _ (q1426 + q1382) _ (@HeckeWeil.Money.payRight 1000 q1419 _ q1412 _ (@HeckeWeil.Money.payRight 1000 q1376 _ _ _ (@HeckeWeil.Money.payLeaf 1000 1000 _)))
     have q1428 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1408 _ q1427)
     have q1429 := HeckeWeil.Money.weakenEq _ _ (Real.log_inv q1333)
     have q1430 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1408 _ q1425) q1428 q1429
     have q1431 := HeckeWeil.Money.stepLL _ _ _ q1417 (HeckeWeil.Money.stepLL _ _ _ q1424 q1430)
     have q1432 := HeckeWeil.Money.payRight _ _ _ q1420 _ (@HeckeWeil.Money.payRight 1000 _ q1382 q1426 q1381 (@HeckeWeil.Money.payRight 1000 _ _ q1380 q1381 (@HeckeWeil.Money.payLeaf 0 1000 q1381)))
     let q1433 := q1380 + HeckeWeil.Money.scale 0 q1381
     have q1434 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log q1335)) _ (HeckeWeil.Money.payLeaf 0 1000 q1385)
     have q1435 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2000 (Real.log (Real.exp (-1)))) _ q1434
     have q1436 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 41115692 1 + (HeckeWeil.Money.scale 1000 (-1) + HeckeWeil.Money.scale 59320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1435
     have q1437 := HeckeWeil.Money.payLeft _ _ _ (q1420 + (q1426 + q1433)) _ q1436
     have q1438 := HeckeWeil.Money.payRight _ _ _ q1420 _ (@HeckeWeil.Money.payRight 1000 q1433 _ q1426 _ (@HeckeWeil.Money.payLeft 1000 q1380 _ _ _ (@HeckeWeil.Money.payLeaf 1000 1000 _)))
     let q1439 := HeckeWeil.Money.scale 41115692 1 + (HeckeWeil.Money.scale 1000 (-1) + HeckeWeil.Money.scale 59320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 2000 (Real.log (Real.exp
       (-1))) + (HeckeWeil.Money.scale 0 (Real.log q1335) + HeckeWeil.Money.scale 1000 q1385))
     have q1440 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1437 (HeckeWeil.Money.payRight _ _ _ q1439 _ q1438)
     let q1445 := HeckeWeil.Money.scale 1000 (Real.log q1332) + q1419
     have q1446 := HeckeWeil.Money.payRight _ _ _ q1445 _ (@HeckeWeil.Money.payLeft 1000 q1426 _ q1433 _ (@HeckeWeil.Money.payRight 1000 q1378 _ _ _ (@HeckeWeil.Money.payLeaf 1000 1000 _)))
     have q1447 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1000 _ _ q1439 _ (@HeckeWeil.Money.payLeft 1000 q1420 _ _ _ (@HeckeWeil.Money.payLeft 1000 q1412 _ q1419 _ (HeckeWeil.Money.payLeaf 0 1000
       (Real.log q1332))))) (HeckeWeil.Money.payRight _ _ _ q1439 _ q1446)
     have q1453 := fun (q1448 : 0 < q1345) (q1449 : 0 ≤ q1344) => have q1452 := (fun (q1450 : q1337 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q1449 q1450) q1448 :); (HeckeWeil.Money.refuteLe _ _ q1452 :)
     have q1456 := HeckeWeil.Money.payLeft _ _ _ q1378 _ (HeckeWeil.Money.payLeaf 0 1000 (Real.log q1334))
     have q1457 := HeckeWeil.Money.payRight _ _ _ q1445 _ (HeckeWeil.Money.payLeft _ _ _ q1433 _ q1456)
     let q1458 := q1445 + (q1379 + q1433)
     have q1459 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1000 q1385) _ (HeckeWeil.Money.payLeaf 0 1000 (Real.log q1335))
     have q1460 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2000 (Real.log (Real.exp (-1)))) _ q1459
     have q1461 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 41115692 1 + (HeckeWeil.Money.scale 1000 (-1) + HeckeWeil.Money.scale 59320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1460
     have q1462 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1439 _ q1457) (HeckeWeil.Money.payLeft _ _ _ q1458 _ q1461)
     have q1468 := fun (q1463 : 0 < q1337) (q1464 : 0 ≤ q1332) => have q1467 := (fun (q1465 : q1336 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q1464 q1465) q1463 :); (HeckeWeil.Money.refuteLe _ _ q1467 :)
     let q1473 := HeckeWeil.Money.scale 2000 (Real.log (Real.exp (-1))) + q1386
     have q1474 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1000 (-1) + HeckeWeil.Money.scale 59320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 1000 41114692 1)
     have q1475 := HeckeWeil.Money.payLeft _ _ _ q1458 _ (HeckeWeil.Money.payLeft _ _ _ q1473 _ q1474)
     let q1476 := HeckeWeil.Money.scale 1000 1 + (HeckeWeil.Money.scale 1000 (-1) + HeckeWeil.Money.scale 59320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1473 + q1458
     have q1477 := HeckeWeil.Money.payScale 5932 6931 q1476 (HeckeWeil.Money.scale 41115692 1 + (HeckeWeil.Money.scale 1000 (-1) + HeckeWeil.Money.scale 59320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1473 + q1458) 1 q1475
     have q1478 := HeckeWeil.Money.payLeaf 59320000 59320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1479 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1000 (-1)) _ q1478
     have q1480 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1000 1) _ q1479
     have q1481 := HeckeWeil.Money.payLeft _ _ _ q1458 _ (HeckeWeil.Money.payLeft _ _ _ q1473 _ q1480)
     let q1482 := HeckeWeil.Money.scale 1000 1 + (HeckeWeil.Money.scale 1000 (-1) + HeckeWeil.Money.scale 118640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1473 + q1458
     have q1483 := HeckeWeil.Money.payScale 5932 10000 q1476 q1482 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1481
     have q1484 := HeckeWeil.Money.payLt _ _ _ _ _ _ q1477 q1483 HeckeWeil.Money.LogConst.lower
     have q1485 := HeckeWeil.Money.payLeaf 59330000 59310000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1486 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1000 (-1)) _ q1485
     have q1487 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1000 1) _ q1486
     have q1488 := HeckeWeil.Money.payLeft _ _ _ q1458 _ (HeckeWeil.Money.payLeft _ _ _ q1473 _ q1487)
     let q1489 := HeckeWeil.Money.scale 1000 1 + (HeckeWeil.Money.scale 1000 (-1) + HeckeWeil.Money.scale 59330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1473 + q1458
     have q1490 := HeckeWeil.Money.payScale 5931 10000 q1489 q1482 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1488
     have q1491 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1000 (-1) + HeckeWeil.Money.scale 59330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 1000 41113692 1)
     have q1492 := HeckeWeil.Money.payLeft _ _ _ q1458 _ (HeckeWeil.Money.payLeft _ _ _ q1473 _ q1491)
     have q1493 := HeckeWeil.Money.payScale 5931 6932 q1489 (HeckeWeil.Money.scale 41114692 1 + (HeckeWeil.Money.scale 1000 (-1) + HeckeWeil.Money.scale 59330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1473 + q1458) 1 q1492
     have q1494 := HeckeWeil.Money.payLt _ _ _ _ _ _ q1490 q1493 HeckeWeil.Money.LogConst.upper
     have q1495 := HeckeWeil.Money.payRight _ _ _ q1379 _ (@HeckeWeil.Money.payRight 1000 _ _ q1380 q1381 (@HeckeWeil.Money.payLeaf 0 1000 q1381))
     have q1496 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 41114692 1 + (HeckeWeil.Money.scale 1000 (-1) + HeckeWeil.Money.scale 59330000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1387) _
       (HeckeWeil.Money.payRight _ _ _ q1445 _ q1495)
     have q1499 := HeckeWeil.Money.payLeaf 59320000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1500 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1000 (-1)) _ q1499
     have q1501 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 41114692 1) _ q1500
     have q1502 := HeckeWeil.Money.payLeft _ _ _ (q1445 + q1383) _ (HeckeWeil.Money.payLeft _ _ _ q1387 _ q1501)
     have q1503 := HeckeWeil.Money.payLeft _ _ _ q1376 _ (HeckeWeil.Money.payLeaf 10000 10000 q300)
     have q1504 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1000 (Real.log q1332)) _ q1503
     have q1505 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 41114692 1 + (HeckeWeil.Money.scale 1000 (-1) + HeckeWeil.Money.scale 59320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1387) _
       (HeckeWeil.Money.payLeft _ _ _ q1383 _ q1504)
     have q1506 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0) q748
     have q1507 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1502 q1505 q1506
     have q1510 := fun (q1375 : ¬q7 ≤ Real.exp (-1)) => have q1441 := (HeckeWeil.Money.refuteLe _ _ (@HeckeWeil.Money.Translate.no _ _ (@HeckeWeil.Money.Translate.r_le q7 _ q1345 _ q1367 (@HeckeWeil.Money.NormLemma.rr _)) q1375) :);
       have q1442 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.relax _ _ (Real.exp_pos (-1))) q1441 :); have q1443 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q1442) :);
       have q1444 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1408 _ q1432) q1440 q1443 :); have q1454 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q1453 q1442 q1370) :);
       have q1455 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1439 _ q1438) q1447 (HeckeWeil.Money.weakenEq _ _ q1454) :); have q1469 := (HeckeWeil.Money.protectCut _ q1468
       (HeckeWeil.Money.protectCut _ q1453 q1442 q1370) (HeckeWeil.Money.DB.evenNN (Focus.s F) 5) :); have q1470 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q1469) :); have q1471 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ q1439 _ q1446) q1462 q1470 :); have q1472 := (HeckeWeil.Money.stepLL _ _ _ q1444 (HeckeWeil.Money.stepLL _ _ _ q1455 q1471) :); have q1497 := (HeckeWeil.Money.DB.logPosLt _ _ (Real.exp_pos
       (-1)) q1441 :); have q1498 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1000 _ _ q1458 _ (@HeckeWeil.Money.payRight 1000 q1387 q1473 _ _ (HeckeWeil.Money.payLeft _ _ _ q1386 _ q1395))) q1496 q1497 :);
       have q1508 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q1484 q1494) (HeckeWeil.Money.stepTL _ _ _ q1498 q1507) :); have q1509 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1407 q1431)
       (HeckeWeil.Money.stepLT _ _ _ q1472 q1508) :); (HeckeWeil.Money.crash _ q1509 :)
     have q1511 := And.intro (byContradiction q1374) (byContradiction q1510)
     have q1512 := @pow_nonneg _ _ _ _ Real.instZeroLEOneClass q216 (And.left q1511) n
     have q1513 := HeckeWeil.Money.DB.mulNN _ _ q1512 (HeckeWeil.Money.DB.evenNN q1 1)
     have q1514 := HeckeWeil.Money.Translate.r_le _ q3 _ _ (HeckeWeil.Money.NormLemma.rr q9) (HeckeWeil.Money.NormLemma.co Real.exp _ _ q179)
     have q1515 := @IsOrderedRing.toMulPosMono _ _ _ Real.instIsOrderedRing
     have q1516 := @pow_le_pow_left₀ _ _ _ _ _ q216 q1515 (And.left q1286) (@And.right _ _ q1286) (j + k + j)
     have q1517 := Real.exp_nat_mul (OfScientific.ofScientific 1 false 20 * Param.L u) (j + k + j)
     have q1518 := @congrArg _ Prop _ _ (fun _a => _a ≤ q3) (Eq.symm q1517)
     let q1520 := Real.exp (Nat.cast (j + k + j) * (OfScientific.ofScientific 1 false 20 * Param.L u))
     have q1529 := fun (q1521 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1522 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q1524 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q1521 :);
       have q1525 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
       (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q1522 :); have q1528 := (fun (q1523 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q1526 := (HeckeWeil.Money.stepTL _ _ _ q1525
       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q1523) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepTT _ _ _ q1524 q1526) :) :); (HeckeWeil.Money.refuteLe _ _ q1528 :)
     have q1530 := HeckeWeil.Money.protectCut _ q1529 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q1531 := HeckeWeil.Money.DB.mulPP _ _ q1530 (@HeckeWeil.Money.stepTL _ _ q368 (@Real.exp_pos _) q1040)
     have q1532 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q369) _ _ _ (HeckeWeil.Money.Bridge.right q15) q1531 q1182
     let q1534 := HeckeWeil.Money.scale 1 q23
     let q1535 := HeckeWeil.Money.scale 100000000000000000000000 q16
     let q1536 := q2 + Nat.cast j
     let q1537 := q15 * q1536
     let q1538 := HeckeWeil.Money.NormLemma.qp 9999999999999999999999 0 * q1537
     let q1539 := HeckeWeil.Money.scale 1 q1538
     let q1540 := HeckeWeil.Money.scale 10000000000000000000000 q1537
     let q1541 := Real.log (Real.exp q1538)
     let q1544 := HeckeWeil.Money.scale 2 q2
     let q1569 := Real.log q23
     let q1570 := HeckeWeil.Money.scale 4096000 q1569
     let q1571 := HeckeWeil.Money.scale 4096000 q329 + q1570
     let q1572 := Real.log q1537
     let q1573 := HeckeWeil.Money.scale 4096000 q1572
     let q1574 := Real.log q1536
     let q1575 := HeckeWeil.Money.scale 4096000 q1574
     let q1576 := q1573 + q1575
     let q1577 := HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + q1576
     let q1578 := q1571 + q1577
     have q1579 := HeckeWeil.Money.payLeaf 4096000 8192000 (Real.log 1)
     let q1580 := Real.log q16
     let q1581 := HeckeWeil.Money.scale 4096000 q1580
     let q1582 := HeckeWeil.Money.scale 4096000 q295 + q1581
     have q1583 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45691453092 1 + HeckeWeil.Money.scale 66017528000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q1582 _ q1579)
     let q1584 := Real.log q1538
     let q1585 := HeckeWeil.Money.scale 4096000 q1584
     let q1586 := q1585 + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 9999999999999999999999 0)) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2384185791015624 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4194303 0)))) + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))))
     have q1587 := HeckeWeil.Money.payLeft _ _ _ q1586 _ (HeckeWeil.Money.payLeft _ _ _ q1578 _ q1583)
     have q1589 := HeckeWeil.Money.payLeaf 0 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 9999999999999999999999 0))
     have q1590 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 2384185791015624 0)) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0)))) _ (HeckeWeil.Money.payRight _ _ _ q1585 _ q1589)
     have q1591 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))))) _ q1590
     let q1592 := HeckeWeil.Money.scale 4096000 (Real.log 1) + q1582
     let q1593 := HeckeWeil.Money.scale 45691453092 1 + HeckeWeil.Money.scale 66017528000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1592 + q1578
     let q1594 := q1585 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9999999999999999999999 0))
     have q1595 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 2384185791015624 0))
     have q1596 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0))) _ q1595
     have q1597 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))))) _ (HeckeWeil.Money.payRight _ _ _ q1594 _ q1596)
     let q1598 := q1594 + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 2384185791015624 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0))))
     let q1599 := q1598 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))))
     let q1600 := q1594 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 2384185791015624 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0)))) + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))))
     let q1601 := q1593 + q1600
     have q1602 := HeckeWeil.Money.payScale 4096000 1 (q1593 + q1599) q1601 (Real.log (HeckeWeil.Money.NormLemma.qp 2384185791015624 0)) (HeckeWeil.Money.payRight _ _ _ q1593 _ q1597)
     have q1603 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0))
     have q1604 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0))) _ q1603
     have q1605 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 2384185791015624 0))) _ q1604
     have q1606 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))))) _ (HeckeWeil.Money.payRight _ _ _ q1594 _ q1605)
     have q1607 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1602 (HeckeWeil.Money.payRight _ _ _ q1593 _ q1606)
     have q1609 := HeckeWeil.Money.payLeaf 66017528000 90112000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1610 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45691453092 1) _ q1609
     have q1611 := HeckeWeil.Money.payLeft _ _ _ q1578 _ (HeckeWeil.Money.payLeft _ _ _ q1592 _ q1610)
     have q1612 := HeckeWeil.Money.payScale 4096000 22 q1601 (HeckeWeil.Money.scale 45691453092 1 + HeckeWeil.Money.scale 66107640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1592 + q1578 + q1600) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1600 _ q1611)
     have q1613 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log 1)
     have q1614 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45691453092 1 + HeckeWeil.Money.scale 66107640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q1582 _ q1613)
     have q1615 := HeckeWeil.Money.payLeft _ _ _ q1600 _ (HeckeWeil.Money.payLeft _ _ _ q1578 _ q1614)
     have q1617 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0))
     have q1618 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0))) _ q1617
     have q1619 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 2384185791015624 0))) _ q1618
     have q1620 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))))) _ (HeckeWeil.Money.payRight _ _ _ q1594 _ q1619)
     let q1621 := HeckeWeil.Money.scale 45691453092 1 + HeckeWeil.Money.scale 66107640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 8192000 (Real.log 1) + q1582) + q1578
     let q1622 := q1594 + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 2384185791015624 0)) + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0))))
     have q1623 := HeckeWeil.Money.payScale 4096000 1 (q1621 + q1599) (q1621 + (q1622 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) (HeckeWeil.Money.payRight _ _ _ q1621 _ q1620)
     have q1624 := HeckeWeil.Money.payLeaf 8192000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))
     have q1625 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 45056000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1624
     have q1626 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))) _ q1625
     have q1627 := HeckeWeil.Money.payRight _ _ _ q1621 _ (HeckeWeil.Money.payRight _ _ _ q1622 _ q1626)
     have q1630 := HeckeWeil.Money.payLeaf 12288000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))
     have q1631 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 45056000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1630
     have q1632 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))) _ q1631
     have q1633 := HeckeWeil.Money.payRight _ _ _ q1621 _ (HeckeWeil.Money.payRight _ _ _ q1598 _ q1632)
     have q1634 := HeckeWeil.Money.payScale 4096000 1 (q1621 + (q1598 + (HeckeWeil.Money.scale 12288000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))))))) (q1621 + (q1598 + (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) q1633
     have q1635 := HeckeWeil.Money.payLeaf 45056000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q1636 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16384000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))) _ q1635
     have q1637 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))) _ q1636
     have q1638 := HeckeWeil.Money.payRight _ _ _ q1621 _ (HeckeWeil.Money.payRight _ _ _ q1598 _ q1637)
     have q1640 := HeckeWeil.Money.payLeaf 8192000 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))
     have q1641 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 49152000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1640
     have q1642 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))) _ q1641
     have q1643 := HeckeWeil.Money.payRight _ _ _ q1621 _ (HeckeWeil.Money.payRight _ _ _ q1598 _ q1642)
     have q1644 := HeckeWeil.Money.payLeaf 49152000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q1645 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))) _ q1644
     have q1646 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))) _ q1645
     have q1647 := HeckeWeil.Money.payRight _ _ _ q1621 _ (HeckeWeil.Money.payRight _ _ _ q1598 _ q1646)
     let q1648 := q1598 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 90112000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))))
     have q1649 := HeckeWeil.Money.payScale 8192000 5 (q1621 + (q1598 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 49152000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))))))) (q1621 + q1648) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q1647
     have q1650 := HeckeWeil.Money.payLeaf 8192000 8192000 (Real.log 1)
     have q1651 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45691453092 1 + HeckeWeil.Money.scale 66107640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q1582 _ q1650)
     have q1652 := HeckeWeil.Money.payLeft _ _ _ q1648 _ (HeckeWeil.Money.payLeft _ _ _ q1578 _ q1651)
     have q1654 := HeckeWeil.Money.payLeaf 45056000 45056000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q1655 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0))) _ q1654
     have q1656 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))) _ q1655
     let q1657 := HeckeWeil.Money.scale 45691453092 1 + HeckeWeil.Money.scale 66107640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 16384000 (Real.log 1) + q1582)
     let q1658 := q1657 + q1578
     have q1659 := HeckeWeil.Money.payRight _ _ _ q1658 _ (HeckeWeil.Money.payRight _ _ _ q1598 _ q1656)
     let q1660 := q1598 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))))
     have q1661 := HeckeWeil.Money.payScale 4096000 11 (q1658 + q1660) (q1658 + (q1598 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 90112000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q1659
     have q1662 := HeckeWeil.Money.payLeaf 0 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0))
     have q1663 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ q1662
     have q1664 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 90112000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1663
     have q1665 := HeckeWeil.Money.payRight _ _ _ q1658 _ (HeckeWeil.Money.payRight _ _ _ q1598 _ q1664)
     have q1666 := HeckeWeil.Money.payRight _ _ _ q1657 _ (@HeckeWeil.Money.payRight 4096000 q1577 _ q1571 _ (@HeckeWeil.Money.payLeft 4096000 _ _ q1576 _ (@HeckeWeil.Money.payLeaf 4096000 4096000 _)))
     have q1668 := HeckeWeil.Money.payLeaf 0 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have q1669 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ q1668
     have q1670 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0))) _ q1669
     have q1671 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1670
     let q1672 := q1571 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + q1576)
     let q1673 := q1657 + q1672
     have q1674 := HeckeWeil.Money.payRight _ _ _ q1673 _ (HeckeWeil.Money.payRight _ _ _ q1598 _ q1671)
     have q1675 := HeckeWeil.Money.payScale 4096000 1 (q1673 + (q1598 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0))))))) (q1673 + (q1598 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q1674
     have q1676 := HeckeWeil.Money.payLeaf 0 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))
     have q1677 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q1676
     have q1678 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0))) _ q1677
     have q1679 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1678
     have q1680 := HeckeWeil.Money.payRight _ _ _ q1673 _ (HeckeWeil.Money.payRight _ _ _ q1598 _ q1679)
     have q1681 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ q1662
     have q1682 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1681
     have q1683 := HeckeWeil.Money.payRight _ _ _ q1673 _ (HeckeWeil.Money.payRight _ _ _ q1598 _ q1682)
     have q1685 := HeckeWeil.Money.payLeaf 66013432000 94208000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1686 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45691453092 1) _ q1685
     let q1687 := HeckeWeil.Money.scale 12288000 (Real.log 1) + q1582
     have q1688 := HeckeWeil.Money.payLeft _ _ _ q1672 _ (HeckeWeil.Money.payLeft _ _ _ q1687 _ q1686)
     let q1689 := q1598 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))))
     let q1690 := HeckeWeil.Money.scale 45691453092 1 + HeckeWeil.Money.scale 66013432000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1687
     let q1691 := q1690 + q1672
     have q1692 := HeckeWeil.Money.payScale 4096000 23 (q1691 + q1689) (HeckeWeil.Money.scale 45691453092 1 + HeckeWeil.Money.scale 66107640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1687 + q1672 + q1689) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1689 _ q1688)
     have q1693 := HeckeWeil.Money.payLeaf 12288000 4096000 (Real.log 1)
     have q1694 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45691453092 1 + HeckeWeil.Money.scale 66107640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q1582 _ q1693)
     have q1695 := HeckeWeil.Money.payLeft _ _ _ q1689 _ (HeckeWeil.Money.payLeft _ _ _ q1672 _ q1694)
     have q1696 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q1676
     have q1697 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0))) _ q1696
     have q1698 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1697
     have q1699 := HeckeWeil.Money.payRight _ _ _ q1691 _ (HeckeWeil.Money.payRight _ _ _ q1598 _ q1698)
     have q1703 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0))) _ (@HeckeWeil.Money.payLeft 4096000 _ q1573 q1575 q1572
       (@HeckeWeil.Money.payLeaf 0 4096000 q1572))
     have q1704 := HeckeWeil.Money.payRight _ _ _ q1690 _ (HeckeWeil.Money.payRight _ _ _ q1571 _ q1703)
     let q1705 := q1598 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))))
     have q1706 := HeckeWeil.Money.payLeft _ _ _ q1581 _ (HeckeWeil.Money.payLeaf 4096000 4096000 q295)
     have q1707 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12288000 (Real.log 1)) _ q1706
     have q1708 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45691453092 1 + HeckeWeil.Money.scale 66013432000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1707
     let q1709 := HeckeWeil.Money.scale 0 q1572
     have q1710 := HeckeWeil.Money.payLeft _ _ _ (q1571 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + (q1709 + q1575))) _ q1708
     have q1711 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0))) _ (@HeckeWeil.Money.payRight 4096000 q1575 _ q1709 q1574
       (@HeckeWeil.Money.payLeaf 4096000 4096000 q1574))
     let q1712 := HeckeWeil.Money.scale 45691453092 1 + HeckeWeil.Money.scale 66013432000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 12288000 (Real.log 1) + (HeckeWeil.Money.scale 8192000 q295 + q1581))
     have q1713 := HeckeWeil.Money.payRight _ _ _ q1712 _ (HeckeWeil.Money.payRight _ _ _ q1571 _ q1711)
     have q1714 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1705 _ q1710) (HeckeWeil.Money.payLeft _ _ _ q1705 _ q1713)
     have q1718 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9999999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 4096000 q1584)
     have q1719 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 2384185791015624 0)) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0)))) _ q1718
     have q1720 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))))) _ q1719
     let q1721 := HeckeWeil.Money.scale 8192000 q1574
     let q1722 := q1712 + (q1571 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + (q1709 + q1721)))
     have q1723 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q1584) _ q1589
     have q1724 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 2384185791015624 0)) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0)))) _ q1723
     have q1725 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))))) _ q1724
     have q1726 := HeckeWeil.Money.payLeft _ _ _ q1721 _ (HeckeWeil.Money.payLeaf 0 4096000 q1572)
     have q1727 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0))) _ q1726
     have q1728 := HeckeWeil.Money.payRight _ _ _ q1712 _ (HeckeWeil.Money.payRight _ _ _ q1571 _ q1727)
     let q1729 := HeckeWeil.Money.scale 0 q1584 + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 9999999999999999999999 0)) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2384185791015624 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0))))
     let q1730 := q1729 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))))
     have q1731 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1722 _ q1725) (HeckeWeil.Money.payLeft _ _ _ q1730 _ q1728)
     have q1732 := HeckeWeil.Money.DB.scaleSame 9999999999999999999999 0 q1537
     let q1735 := q1573 + q1721
     have q1736 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + q1735) _ (@HeckeWeil.Money.payLeft 4096000 q779 _ q1570 q329
       (@HeckeWeil.Money.payLeaf 0 4096000 q329))
     have q1737 := HeckeWeil.Money.payLeft _ _ _ q1730 _ (HeckeWeil.Money.payRight _ _ _ q1712 _ q1736)
     have q1738 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 4096000 _ _ q1730 q295 (@HeckeWeil.Money.payLeft 4096000 q1690 q1712 _ q295 q1708)) q1737
     have q1739 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 q295) _ (HeckeWeil.Money.payLeaf 4096000 4096000 q1580)
     have q1740 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12288000 (Real.log 1)) _ q1739
     have q1741 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45691453092 1 + HeckeWeil.Money.scale 66013432000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1740
     let q1742 := q779 + q1570
     have q1743 := HeckeWeil.Money.payLeft _ _ _ (q1742 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + q1735)) _ q1741
     have q1749 := fun (q1744 : 0 < q1537) (q1745 : 0 ≤ q1536) => have q1748 := (fun (q1746 : q15 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q1746 q1745) q1744 :); (HeckeWeil.Money.refuteLe _ _ q1748 :)
     have q1750 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.Translate.nadd j k) (HeckeWeil.Money.NormLemma.rr (Nat.cast j))
     have q1751 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nadd (j + k) j) q1750
     have q1757 := fun (q1752 : 0 < q1537) (q1753 : 0 ≤ q15) => have q1756 := (fun (q1754 : q1536 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q1753 q1754) q1752 :); (HeckeWeil.Money.refuteLe _ _ q1756 :)
     have q1762 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0))
     have q1763 := HeckeWeil.Money.payRight _ _ _ q1742 _ (HeckeWeil.Money.payLeft _ _ _ q1735 _ q1762)
     have q1764 := HeckeWeil.Money.payLeft _ _ _ q1730 _ (HeckeWeil.Money.payRight _ _ _ q1690 _ q1763)
     have q1765 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1764 (HeckeWeil.Money.payLeft _ _ _ q1730 _ q1743)
     let q1766 := HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + q1735
     have q1767 := HeckeWeil.Money.payLeft _ _ _ q1766 _ (@HeckeWeil.Money.payRight 4096000 q1570 _ q779 q1569 (@HeckeWeil.Money.payLeaf 4096000 4096000 q1569))
     have q1768 := HeckeWeil.Money.payLeft _ _ _ q1730 _ (HeckeWeil.Money.payRight _ _ _ q1690 _ q1767)
     have q1769 := HeckeWeil.Money.DB.scaleSame 99999999999999999999999 0 q16
     let q1773 := q779 + HeckeWeil.Money.scale 8192000 q1569 + q1766
     have q1774 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 66013432000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 45691453092 1)
     have q1775 := HeckeWeil.Money.payLeft _ _ _ q1773 _ (HeckeWeil.Money.payLeft _ _ _ q1687 _ q1774)
     let q1776 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 66013432000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1687 + q1773 + q1730
     let q1777 := q1690 + q1773
     let q1778 := q1777 + q1730
     have q1779 := HeckeWeil.Money.payScale 6592332 6931 q1776 q1778 1 (HeckeWeil.Money.payLeft _ _ _ q1730 _ q1775)
     have q1780 := HeckeWeil.Money.payLeaf 66013432000 65923320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1781 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q1780
     have q1782 := HeckeWeil.Money.payLeft _ _ _ q1773 _ (HeckeWeil.Money.payLeft _ _ _ q1687 _ q1781)
     let q1783 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 131936752000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1687 + q1773 + q1730
     have q1784 := HeckeWeil.Money.payScale 6592332 10000 q1776 q1783 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1730 _ q1782)
     have q1786 := HeckeWeil.Money.payLeaf 66022942000 65913810000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1787 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q1786
     have q1788 := HeckeWeil.Money.payLeft _ _ _ q1773 _ (HeckeWeil.Money.payLeft _ _ _ q1687 _ q1787)
     let q1789 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 66022942000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1687 + q1773 + q1730
     have q1790 := HeckeWeil.Money.payScale 6591381 10000 q1789 q1783 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1730 _ q1788)
     have q1791 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 66022942000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 45691453092 1)
     have q1792 := HeckeWeil.Money.payLeft _ _ _ q1773 _ (HeckeWeil.Money.payLeft _ _ _ q1687 _ q1791)
     let q1793 := HeckeWeil.Money.scale 45691453092 1 + HeckeWeil.Money.scale 66022942000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1687 + q1773 + q1730
     have q1794 := HeckeWeil.Money.payScale 6591381 6932 q1789 q1793 1 (HeckeWeil.Money.payLeft _ _ _ q1730 _ q1792)
     have q1796 := HeckeWeil.Money.payLeaf 66013432000 9510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1797 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45691453092 1) _ q1796
     have q1798 := HeckeWeil.Money.payLeft _ _ _ q1773 _ (HeckeWeil.Money.payLeft _ _ _ q1687 _ q1797)
     have q1799 := HeckeWeil.Money.payScale 1000 9510 q1778 q1793 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1730 _ q1798)
     have q1800 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ q1668
     have q1801 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0))) _ q1800
     have q1802 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1801
     have q1803 := HeckeWeil.Money.payRight _ _ _ q1777 _ (HeckeWeil.Money.payRight _ _ _ q1729 _ q1802)
     have q1804 := HeckeWeil.Money.payScale 1000 4096 q1778 (q1777 + (q1729 + (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q1803
     have q1806 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 9999999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 4096000 q1584)
     have q1807 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 2384185791015624 0)) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 244140624 0)) + HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0)))) _ q1806
     have q1808 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + HeckeWeil.Money.scale 45056000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 4096000
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))))) _ q1807
     have q1809 := HeckeWeil.Money.payRight _ _ _ (q1690 + (q1742 + q1766)) _ q1808
     have q1811 := HeckeWeil.Money.payRight _ _ _ q1573 _ (HeckeWeil.Money.payLeaf 4096000 4096000 q1574)
     have q1812 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0))) _ q1811
     have q1813 := HeckeWeil.Money.payRight _ _ _ q1690 _ (HeckeWeil.Money.payRight _ _ _ q1742 _ q1812)
     let q1814 := q1742 + q1577
     have q1815 := HeckeWeil.Money.payLeaf 66013432000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1816 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45691453092 1) _ q1815
     have q1817 := HeckeWeil.Money.payLeft _ _ _ q1814 _ (HeckeWeil.Money.payLeft _ _ _ q1687 _ q1816)
     let q1818 := HeckeWeil.Money.scale 45691453092 1 + HeckeWeil.Money.scale 66017528000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1687
     have q1819 := HeckeWeil.Money.payScale 4096000 1 (q1690 + q1814 + q1586) (q1818 + q1814 + q1586) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1586 _ q1817)
     have q1820 := HeckeWeil.Money.payLeft _ _ _ q1577 _ (@HeckeWeil.Money.payLeft 4096000 q779 _ q1570 q329 (@HeckeWeil.Money.payLeaf 0 4096000 q329))
     have q1821 := HeckeWeil.Money.payLeft _ _ _ q1586 _ (HeckeWeil.Money.payRight _ _ _ q1818 _ q1820)
     have q1827 := fun (q1533 : q1534 = q1535 → q40 = q23 → q1539 = q1540 → q1541 = q1538 → q40 < q1541 → 0 ≤ q16 → 0 < q1537) (q1542 : (q2 = q2) → (q1536 = q1536) → (HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) → (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) → (1 ≤ q1536) → (@LE.le ℝ _ 0 (Nat.cast k)) → 0 < q2) (q1543 : q1536 ≤ q1544)
       (q1545 : q23 < q1538) (q1546 : q40 < q1541) (q1547 : HeckeWeil.Money.scale 9510 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q1548 : Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0) = HeckeWeil.Money.scale 23 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1549 : Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) (q1550 : Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0) = HeckeWeil.Money.scale 11 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 41943039 0)) (q1551 : Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0) = HeckeWeil.Money.scale 5 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (q1552 : Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 9765624 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) (q1553 : Real.log (HeckeWeil.Money.NormLemma.qp 2384185791015624 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 244140624 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 9765624 0)) (q1554 : Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0) = HeckeWeil.Money.scale 22 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1555 : Real.log
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 2384185791015624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0)) (q1556 : HeckeWeil.Money.scale 10000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q1557 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1558 : Real.log 1 = 0)
       (q1559 : 0 ≤ q1536) (q1560 : 0 ≤ q2) (q1561 : @LE.le ℝ _ 0 (Nat.cast k)) (q1562 : q1541 = q1538) (q1563 : q1539 = q1540) (q1564 : q40 = q23) (q1565 : q1534 = q1535) (q1566 : q1536 = q1536) (q1567 : q2 = q2) =>
       have q1588 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1587 (@HeckeWeil.Money.payZero 8192000 _) (HeckeWeil.Money.weakenEq _ _ q1558) :); have q1608 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ q1593 _ q1591) q1607 (@HeckeWeil.Money.weakenEq _ _ q1555) :); have q1616 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1593 _ q1606)
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1612 q1615) (@HeckeWeil.Money.weakenEq _ _ q1554) :); have q1628 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4096000 q1599 q1600 _ _ q1597)
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1623 q1627) (@HeckeWeil.Money.weakenEq _ _ q1553) :); have q1629 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1588 q1608) (HeckeWeil.Money.stepLL _ _ _ q1616 q1628) :);
       have q1639 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4096000 _ _ q1621 _ (@HeckeWeil.Money.payLeft 4096000 q1598 q1622 _ _ (HeckeWeil.Money.payRight _ _ _ q1594 _ q1619)))
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1634 q1638) (@HeckeWeil.Money.weakenEq _ _ q1552) :); have q1653 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1643 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1649 q1652)
       (@HeckeWeil.Money.weakenEq _ _ q1551) :); have q1667 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1661 q1665) (HeckeWeil.Money.payLeft _ _ _ q1660 _ q1666) (@HeckeWeil.Money.flipEq _ _ q1550) :);
       have q1684 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1675 q1680) q1683 (@HeckeWeil.Money.flipEq _ _ q1549) :); have q1700 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1692 q1695) q1699 (@HeckeWeil.Money.flipEq _ _ q1548) :); have q1701 := (HeckeWeil.Money.stepLL _ _ _ q1667 (HeckeWeil.Money.stepLL _ _ _ q1684 q1700) :);
       have q1702 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1639 q1653) q1701 :); have q1785 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1779 q1784 q1557 :);
       have q1795 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1790 q1794 q1556 :); have q1805 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1799 q1804 q1547 :); have q1826 := (fun (q1568 : 0 ≤ q15) => have q1715 := (q1533 q1565 q1564 q1563 q1562 q1546
       (HeckeWeil.Money.DB.mulNN _ _ q1568 q1560) :); have q1716 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q1715) :); have q1717 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ q1705 _ q1704) q1714 q1716 :); have q1733 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.Same.pos q1732 q1715) :); have q1734 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ q1722 _ q1720) q1731 (HeckeWeil.Money.weakenEq _ _ q1733) :); have q1758 := (HeckeWeil.Money.Translate.unitP _ (HeckeWeil.Money.Translate.nWhole _ _ q1751)
       (HeckeWeil.Money.protectCut _ q1757 q1715 q1568) :); have q1759 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.protectCut _ q1749 q1715 q1559) (q1542 q1567 q1566 q1557 q1556 q1758 q1561) :);
       have q1760 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q1759) :); have q1761 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1738 (HeckeWeil.Money.payLeft _ _ _ q1730 _ q1743) q1760 :);
       have q1770 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.Same.pos q1769 q1759) :); have q1771 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1765 q1768 (HeckeWeil.Money.flipEq _ _ q1770) :);
       have q1772 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1717 q1734) (HeckeWeil.Money.stepLL _ _ _ q1761 q1771) :); have q1810 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 4096000 _ q1777 _ q1569
       (HeckeWeil.Money.payRight _ _ _ q1690 _ q1767)) q1809 (@HeckeWeil.Money.Bridge.cmpLt _ q23 q1569 (@HeckeWeil.Money.Bridge.right q23) _ q1538 q1584 (@HeckeWeil.Money.Bridge.right q1538)
       (HeckeWeil.Money.DB.Same.pos q1769 q1759) q1545) :); have q1822 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1586 _ q1813) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1819 q1821)
       (@HeckeWeil.Money.Bridge.cmpLe _ q1536 q1574 (@HeckeWeil.Money.Bridge.right q1536) _ q1544 _ (@HeckeWeil.Money.Bridge.dyadic _ q2 q329 (HeckeWeil.Money.Bridge.right q2) 1) (HeckeWeil.Money.protectCut _ q1757 q1715 q1568) q1543) :);
       have q1823 := (HeckeWeil.Money.stepLT _ _ _ q1805 (HeckeWeil.Money.stepTL _ _ _ q1810 q1822) :); have q1824 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q1785 q1795) q1823 :);
       have q1825 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1629 q1702) (HeckeWeil.Money.stepLT _ _ _ q1772 q1824) :); (HeckeWeil.Money.crash _ q1825 :) :); (HeckeWeil.Money.refuteLe _ _ q1826 :)
     let q1835 := HeckeWeil.Money.scale 1 q1541
     let q1836 := HeckeWeil.Money.scale 1 q40 + q1835
     let q1837 := q1534 + q1836
     have q1838 := HeckeWeil.Money.payLeft _ _ _ q1837 _ (@HeckeWeil.Money.payRight 100000000000000000000000 _ _ q1540 q16 (@HeckeWeil.Money.payRight 100000000000000000000000 _ q1535 q1539 q16
       (@HeckeWeil.Money.payLeaf 0 100000000000000000000000 q16)))
     let q1839 := HeckeWeil.Money.scale 0 q16
     let q1840 := q1539 + q1839
     let q1841 := q1540 + q1840
     let q1842 := q1841 + q1837
     have q1843 := HeckeWeil.Money.payScale 1 100000000000000000000000 q1842 (q1540 + (q1539 + q1535) + q1837) q16 q1838
     have q1844 := HeckeWeil.Money.payScale 1 1 q1842 (q1841 + (HeckeWeil.Money.scale 2 q23 + q1836)) q23 (@HeckeWeil.Money.payRight 1 q1837 _ q1841 q23 (@HeckeWeil.Money.payLeft 1 q1534 _ q1836 q23 (@HeckeWeil.Money.payLeaf 1 1 q23)))
     have q1846 := HeckeWeil.Money.payRight _ _ _ q1841 _ (@HeckeWeil.Money.payRight 1 q1836 _ q1534 q40 (@HeckeWeil.Money.payLeft 1 _ _ q1835 q40 (@HeckeWeil.Money.payLeaf 1 1 q40)))
     let q1848 := HeckeWeil.Money.scale 2 q40
     let q1849 := q1534 + (q1848 + q1835)
     have q1850 := HeckeWeil.Money.payLeft _ _ _ q1849 _ (@HeckeWeil.Money.payRight 1 _ q1840 q1540 q1538 (@HeckeWeil.Money.payLeft 1 _ q1539 q1839 q1538 (@HeckeWeil.Money.payLeaf 0 1 q1538)))
     let q1851 := HeckeWeil.Money.scale 0 q1538 + q1839
     let q1852 := q1540 + q1851 + q1849
     have q1853 := HeckeWeil.Money.payScale 1 1 q1852 (q1841 + q1849) q1538 q1850
     let q1854 := HeckeWeil.Money.scale 20000000000000000000000 q1537
     let q1855 := q1854 + q1851
     have q1856 := HeckeWeil.Money.payScale 1 10000000000000000000000 q1852 (q1855 + q1849) q1537 (@HeckeWeil.Money.payLeft 10000000000000000000000 _ _ q1849 q1537 (@HeckeWeil.Money.payLeft 10000000000000000000000 q1540 _ q1851 q1537
       (@HeckeWeil.Money.payLeaf 10000000000000000000000 10000000000000000000000 q1537)))
     have q1859 := HeckeWeil.Money.payRight _ _ _ q1855 _ (@HeckeWeil.Money.payRight 1 _ _ q1534 q1541 (@HeckeWeil.Money.payRight 1 _ q1835 q1848 q1541 (@HeckeWeil.Money.payLeaf 0 1 q1541)))
     have q1860 := HeckeWeil.Money.payRight _ _ _ q1854 _ (@HeckeWeil.Money.payLeft 1 _ q1539 q1839 q1538 (@HeckeWeil.Money.payLeaf 0 1 q1538))
     have q1861 := HeckeWeil.Money.payLeft _ _ _ (q1534 + (q1848 + HeckeWeil.Money.scale 0 q1541)) _ q1860
     let q1863 := q1854 + q1840
     have q1864 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q1541) _ (HeckeWeil.Money.payLeaf 1 1 q40)
     have q1865 := HeckeWeil.Money.payRight _ _ _ q1863 _ (HeckeWeil.Money.payRight _ _ _ q1534 _ q1864)
     have q1866 := HeckeWeil.Money.payRight _ _ _ q1863 _ (@HeckeWeil.Money.payRight 1 _ q1836 q1534 q1541 (@HeckeWeil.Money.payRight 1 _ q1835 _ q1541 (@HeckeWeil.Money.payLeaf 0 1 q1541)))
     have q1868 := HeckeWeil.Money.payLeft _ _ _ q1837 _ (@HeckeWeil.Money.payRight 100000000000000000000000 q1840 _ q1854 q16 (@HeckeWeil.Money.payRight 100000000000000000000000 q1839 q1535 q1539 q16
       (@HeckeWeil.Money.payLeaf 0 100000000000000000000000 q16)))
     have q1870 := HeckeWeil.Money.payLeaf 10000000000000000000000 10000000000000000000000 q1537
     have q1871 := HeckeWeil.Money.payLeft _ _ _ (q1539 + q1535) _ q1870
     have q1872 := HeckeWeil.Money.payZero 10000000000000000000000 (q1540 + (q1539 + q1535) + q1837)
     have q1877 := fun (q1828 : q1534 = q1535) (q1829 : q40 = q23) (q1830 : q1539 = q1540) (q1831 : q1541 = q1538) (q1832 : q40 < q1541) (q1833 : 0 ≤ q16) => have q1845 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1843 q1844
       (HeckeWeil.Money.flipEq _ _ q1828) :); have q1847 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 q1837 _ q1841 q23 (@HeckeWeil.Money.payLeft 1 q1534 _ q1836 q23 (@HeckeWeil.Money.payLeaf 1 1 q23))) q1846
       (HeckeWeil.Money.flipEq _ _ q1829) :); have q1857 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1853 q1856 (HeckeWeil.Money.weakenEq _ _ q1830) :); have q1858 := (HeckeWeil.Money.stepLL _ _ _ q1845
       (HeckeWeil.Money.stepLL _ _ _ q1847 q1857) :); have q1862 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1859 q1861 (HeckeWeil.Money.weakenEq _ _ q1831) :); have q1867 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1865 q1866 q1832 :);
       have q1869 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 100000000000000000000000 _) q1868 q1833 :); have q1876 := (fun (q1834 : q1537 ≤ 0) => have q1873 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ q1837 _ q1871) q1872 q1834 :); have q1874 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1862 q1867) (HeckeWeil.Money.stepLL _ _ _ q1869 q1873) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepLT _ _ _ q1858 q1874) :) :); (HeckeWeil.Money.refuteLe _ _ q1876 :)
     let q1885 := q1544 + (HeckeWeil.Money.scale 1 q1536 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q1886 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Nat.cast k)) _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast j))
     have q1887 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6932 1) _ q1886
     have q1888 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast j)) _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast k))
     have q1889 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6932 1) _ q1888
     have q1890 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1885 _ q1887) (HeckeWeil.Money.payLeft _ _ _ q1885 _ q1889)
     have q1892 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1 q1536)
     have q1893 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 q2) _ q1892
     have q1894 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6932 1 + (HeckeWeil.Money.scale 0 (Nat.cast j) + HeckeWeil.Money.scale 0 (Nat.cast k))) _ q1893
     let q1895 := HeckeWeil.Money.scale 0 q1536
     have q1896 := HeckeWeil.Money.payLeft _ _ _ (q1895 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 3 1 q2)
     have q1897 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6932 1 + (HeckeWeil.Money.scale 0 (Nat.cast j) + HeckeWeil.Money.scale 0 (Nat.cast k))) _ q1896
     let q1898 := HeckeWeil.Money.scale 4 q2
     let q1899 := q1898 + (q1895 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q1900 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1897 (HeckeWeil.Money.payLeft _ _ _ q1899 _ q1887)
     let q1902 := HeckeWeil.Money.scale 1 (Nat.cast j) + HeckeWeil.Money.scale 0 (Nat.cast k)
     let q1903 := HeckeWeil.Money.scale 1 1 + q1902
     let q1904 := q1903 + q1899
     let q1905 := HeckeWeil.Money.scale 6932 1 + q1902
     have q1906 := HeckeWeil.Money.payScale 1 6931 q1904 (q1905 + q1899) 1 (@HeckeWeil.Money.payLeft 6931 _ _ q1899 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 6931 _)))
     have q1907 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q1908 := HeckeWeil.Money.payRight _ _ _ q1898 _ (HeckeWeil.Money.payRight _ _ _ q1895 _ q1907)
     have q1909 := HeckeWeil.Money.payScale 1 10000 q1904 (q1903 + (q1898 + (q1895 + HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payRight _ _ _ q1903 _ q1908)
     have q1912 := HeckeWeil.Money.payScale 1 6932 q1904 (HeckeWeil.Money.scale 6933 1 + q1902 + q1899) 1 (@HeckeWeil.Money.payLeft 6932 q1903 _ q1899 _ (@HeckeWeil.Money.payLeft 6932 _ _ q1902 _ (@HeckeWeil.Money.payLeaf 1 6932 _)))
     have q1920 := fun (q1878 : q2 = q2) (q1879 : q1536 = q1536) (q1880 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1881 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q1882 : 1 ≤ q1536) (q1883 : @LE.le ℝ _ 0 (Nat.cast k)) => have q1891 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1890 (@HeckeWeil.Money.payRight 1 q1885 _ _ q2
       (@HeckeWeil.Money.payLeft 1 q1544 _ _ q2 (@HeckeWeil.Money.payLeaf 2 1 q2))) (HeckeWeil.Money.flipEq _ _ q1878) :); have q1901 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1894 q1900 (HeckeWeil.Money.weakenEq _ _ q1879) :);
       have q1910 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1906 q1909 q1880 :); have q1911 := (HeckeWeil.Money.stepLT _ _ _ q1891 (HeckeWeil.Money.stepLT _ _ _ q1901 q1910) :);
       have q1913 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1909 q1912 q1881 :); have q1914 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q1905 _ q1899 _ (@HeckeWeil.Money.payLeft 1 _ _ q1902 _
       (@HeckeWeil.Money.payLeaf 6932 1 _))) (@HeckeWeil.Money.payRight 1 q1899 _ q1905 q1536 (@HeckeWeil.Money.payRight 1 _ _ q1898 q1536 q1892)) q1882 :); have q1919 := (fun (q1884 : q2 ≤ 0) =>
       have q1915 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 q1885 _ q1905 q2 (@HeckeWeil.Money.payLeft 2 q1544 q1898 _ q2 (@HeckeWeil.Money.payLeaf 2 2 q2))) (@HeckeWeil.Money.payZero 2 _) q1884 :);
       have q1916 := (HeckeWeil.Money.stepLL _ _ _ q1915 (@HeckeWeil.Money.payLe 1 _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) (HeckeWeil.Money.payLeft _ _ _ q1885 _ q1889) q1883) :); have q1917 := (HeckeWeil.Money.stepTL _ _ _
       (HeckeWeil.Money.stepTL _ _ _ q1913 q1914) q1916 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q1911 q1917) :) :); (HeckeWeil.Money.refuteLe _ _ q1919 :)
     have q1925 := HeckeWeil.Money.payLeft _ _ _ (q1544 + HeckeWeil.Money.scale 1 q1536) _ q1886
     have q1926 := HeckeWeil.Money.payLeft _ _ _ (q1544 + HeckeWeil.Money.scale 1 q1536) _ q1888
     have q1927 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q1536) _ (HeckeWeil.Money.payLeaf 2 1 q2)
     have q1928 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Nat.cast j) + HeckeWeil.Money.scale 0 (Nat.cast k)) _ q1927
     have q1931 := HeckeWeil.Money.payScale 1 2 (q1902 + (q1544 + q1895)) (q1902 + (q1898 + q1895)) q2 (@HeckeWeil.Money.payRight 2 _ _ q1902 q2 (@HeckeWeil.Money.payLeft 2 q1544 q1898 q1895 q2 (@HeckeWeil.Money.payLeaf 2 2 q2)))
     have q1936 := fun (q1921 : q2 = q2) (q1922 : q1536 = q1536) (q1923 : @LE.le ℝ _ 0 (Nat.cast k)) => have q1929 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1925 q1926) q1928
       (HeckeWeil.Money.flipEq _ _ q1921) :); have q1930 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q1536 (@HeckeWeil.Money.payRight 1 q1895 _ _ q1536 (HeckeWeil.Money.payLeaf 0 1 q1536)))
       (@HeckeWeil.Money.payPlus 1 _ _ _ q2 _ (@HeckeWeil.Money.payRight 1 _ _ _ q2 (@HeckeWeil.Money.payLeft 1 _ q1898 q1895 q2 (HeckeWeil.Money.payLeaf 3 1 q2))) (@HeckeWeil.Money.payLeft 1 _ q1902 _ _ q1886))
       (HeckeWeil.Money.weakenEq _ _ q1922) :); have q1935 := (fun (q1924 : q1544 < q1536) => have q1932 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1931 (@HeckeWeil.Money.payRight 1 _ _ q1902 q1536
       (@HeckeWeil.Money.payRight 1 q1895 _ q1544 q1536 (HeckeWeil.Money.payLeaf 0 1 q1536))) q1924 :); have q1933 := (HeckeWeil.Money.stepTL _ _ _ q1932 (@HeckeWeil.Money.payLe 1 _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) q1926 q1923) :);
       have q1934 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1929 q1930) q1933 :); (HeckeWeil.Money.crash _ q1934 :) :); (HeckeWeil.Money.refuteLt _ _ q1935 :)
     have q1937 := HeckeWeil.Money.protectCut _ q1936 (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.rr q1536) q786
     have q1943 := HeckeWeil.Money.payRight _ _ _ (q1539 + HeckeWeil.Money.scale 0 q23) _ (@HeckeWeil.Money.payRight 1 _ q1835 q1848 q1541 (@HeckeWeil.Money.payLeaf 0 1 q1541))
     have q1944 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q23) _ (HeckeWeil.Money.payLeaf 1 1 q1538)
     have q1945 := HeckeWeil.Money.payLeft _ _ _ (q1848 + HeckeWeil.Money.scale 0 q1541) _ q1944
     have q1947 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q1538 + HeckeWeil.Money.scale 0 q23) _ q1864
     have q1948 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q40) _ (HeckeWeil.Money.payLeaf 0 1 q1541)
     have q1949 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q1538 + HeckeWeil.Money.scale 0 q23) _ q1948
     have q1954 := fun (q1938 : q40 = q23) (q1939 : q1541 = q1538) (q1940 : q40 < q1541) => have q1942 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q1836 q23 (@HeckeWeil.Money.payRight 1 _ q1534 q1539 q23
       (@HeckeWeil.Money.payLeaf 0 1 q23))) (@HeckeWeil.Money.payRight 1 q1836 _ _ q40 (@HeckeWeil.Money.payLeft 1 _ q1848 q1835 q40 (HeckeWeil.Money.payLeaf 1 1 q40))) (HeckeWeil.Money.flipEq _ _ q1938) :);
       have q1946 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1943 q1945 (HeckeWeil.Money.weakenEq _ _ q1939) :); have q1950 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1947 q1949 q1940 :); have q1953 := (fun (q1941 : q1538 ≤ q23) =>
       have q1951 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q1836 q1538 q1944) (@HeckeWeil.Money.payLeft 1 _ _ q1836 q23 (@HeckeWeil.Money.payRight 1 _ q1534 q1539 q23
       (@HeckeWeil.Money.payLeaf 0 1 q23))) q1941 :); have q1952 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1942 q1946) (HeckeWeil.Money.stepTL _ _ _ q1950 q1951) :); (HeckeWeil.Money.crash _ q1952 :) :);
       (HeckeWeil.Money.refuteLe _ _ q1953 :)
     have q1955 := HeckeWeil.Money.NormLemma.co Real.exp _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q1538 (@HeckeWeil.Money.NormLemma.co₂ _ _ q1536 _ q292 q1751 q683) (@HeckeWeil.Money.NormLemma.tr _ _ q1538
       (@HeckeWeil.Money.NormLemma.ticomm q1536 q292) (@HeckeWeil.Money.NormLemma.tiass _ q15 q1536)))
     have q1956 := HeckeWeil.Money.Translate.r_le q1520 q3 _ _ q1955 (HeckeWeil.Money.NormLemma.co Real.exp _ _ q179)
     have q1960 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
     have q1961 := HeckeWeil.Money.LogConst.splitLog 8388607 1 23 0 rfl
     have q1962 := HeckeWeil.Money.LogConst.splitLog 41943039 4 1 8388607 rfl
     have q1963 := HeckeWeil.Money.LogConst.splitLog 99999999999999999999999 24 11 41943039 rfl
     have q1964 := HeckeWeil.Money.LogConst.splitLog 9765624 24 5 0 rfl
     have q1965 := HeckeWeil.Money.LogConst.splitLog 244140624 9765624 1 24 rfl
     have q1966 := HeckeWeil.Money.LogConst.splitLog 2384185791015624 244140624 1 9765624 rfl
     have q1967 := HeckeWeil.Money.LogConst.splitLog 4194303 1 22 0 rfl
     have q1968 := HeckeWeil.Money.LogConst.splitLog 9999999999999999999999 2384185791015624 1 4194303 rfl
     have q1969 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.Translate.nadd j k)
     have q1970 := HeckeWeil.Money.DB.mulScale 9999999999999999999999 0 q1537
     have q1971 := HeckeWeil.Money.DB.mulScale 99999999999999999999999 0 q16
     have q1974 := fun (q1519 : ¬q1520 ≤ q3) => have q1957 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q1956 q1519) :); have q1958 := (HeckeWeil.Money.DB.logPosLt _ _ (Real.exp_pos q23) q1957 :);
       have q1959 := (HeckeWeil.Money.protectCut _ q1954 (Real.log_exp q23) (Real.log_exp q1538) q1958 :); have q1972 := (HeckeWeil.Money.protectCut _ q1827 (HeckeWeil.Money.protectCut _ q1877)
       (HeckeWeil.Money.protectCut _ q1920) q1937 q1959 q1958 q1960 q1961 q1962 q1963 q1964 q1965 q1966 q1967 q1968 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one
       (HeckeWeil.Money.Translate.nn _ _ q1751) q1969 q786 (Real.log_exp q1538) q1970 (Real.log_exp q23) q1971 (HeckeWeil.Money.NormLemma.rr q1536) (HeckeWeil.Money.NormLemma.rr q2) :);
       (HeckeWeil.Money.badPair _ _ q1532 (HeckeWeil.Money.relax _ _ q1972) :)
     have q1975 := LE.le.trans q1516 (Eq.mpr (id q1518) (byContradiction q1974))
     have q1978 := HeckeWeil.Money.payLeaf 1000000000 1000000000 q42
     have q1979 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2000000000 q40) _ q1978
     have q1980 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1000000000 (Real.log (Real.exp (-τ)))) _ q1979
     have q1981 := HeckeWeil.Money.payLeft _ _ _ q1322 _ (HeckeWeil.Money.payRight _ _ _ q38 _ q1980)
     have q1982 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1000000000 (Real.log (Real.exp (-τ)))) _ (@HeckeWeil.Money.payLeft 1000000000 _ _ q43 q40 (@HeckeWeil.Money.payLeaf 2000000000 1000000000 q40))
     have q1983 := HeckeWeil.Money.payLeft _ _ _ q1322 _ (HeckeWeil.Money.payRight _ _ _ q38 _ q1982)
     have q1989 := fun (q1984 : 0 < q46) (q1985 : 0 ≤ q8) => have q1988 := (fun (q1986 : q41 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q1985 q1986) q1984 :); (HeckeWeil.Money.refuteLe _ _ q1988 :)
     have q1991 := HeckeWeil.Money.Translate.r_le _ q3 _ _ q158 (HeckeWeil.Money.NormLemma.co Real.exp _ _ q179)
     let q1993 := HeckeWeil.Money.scale 147427335468496589295507048669813577613312 q23 + HeckeWeil.Money.scale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     let q1994 := q1993 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147496037211207591809834775284242429660626944
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721328047555029547449993875036607535164424192
       (Real.log 1))
     have q1995 := HeckeWeil.Money.payLeaf 0 14742733546849658929550704866981357761157900000000000000000000000 q16
     let q1996 := HeckeWeil.Money.scale 14742733546849658929550704866981357761157900000000000000000000000 q15
     have q1997 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 1) _
       (HeckeWeil.Money.payRight _ _ _ q1996 _ q1995)
     let q1998 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q1580
     let q1999 := HeckeWeil.Money.scale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 q295 + q1998
     let q2000 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q329
     let q2001 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q1569
     let q2002 := q1999 + (q2000 + q2001)
     let q2003 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + HeckeWeil.Money.scale 147427335468496589295507048669813577613312 q40
     let q2004 := HeckeWeil.Money.scale 147427335468496589295507048669813577613312 q42
     let q2005 := Real.log q1
     let q2006 := HeckeWeil.Money.scale 294854670936993178591014097339627155226624 q2005
     let q2007 := q2003 + (q2004 + q2006)
     let q2008 := q2002 + q2007
     have q2009 := HeckeWeil.Money.payLeft _ _ _ q2008 _ (HeckeWeil.Money.payLeft _ _ _ q1994 _ q1997)
     let q2010 := HeckeWeil.Money.scale 294854670936993178591014097339627155226624 q319
     let q2011 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q320
     let q2012 := q2010 + q2011
     let q2013 : ℝ := Nat.cast k * Nat.cast j
     let q2014 := Real.log q2013
     let q2015 := HeckeWeil.Money.scale 294854670936993178591014097339627155226624 q2014
     let q2016 := Real.log (Nat.cast k)
     let q2017 := q2015 + HeckeWeil.Money.scale 294854670936993178591014097339627155226624 q2016
     let q2018 := q2012 + q2017
     let q2019 := HeckeWeil.Money.scale 294854670936993178591014097339627155226624 q324
     let q2020 := q318 * q2013
     let q2021 := Real.log q2020
     let q2022 := HeckeWeil.Money.scale 294854670936993178591014097339627155226624 q2021
     let q2023 := q2019 + q2022
     let q2024 := HeckeWeil.Money.scale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 q370
     let q2025 := HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652718969210187533602021265762257890517922611200
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q2024
     let q2026 := q2023 + q2025
     let q2027 := HeckeWeil.Money.scale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 q371
     let q2028 := q2027 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q375 + (HeckeWeil.Money.scale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248
       (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 11920928955078124 0))) + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744
       (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     let q2029 := q2018 + q2026 + q2028
     let q2030 := HeckeWeil.Money.scale 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 1 + (q1996 + q1839)
     let q2031 := q2030 + q1994 + q2008 + q2029
     let q2032 := q1996 + HeckeWeil.Money.scale 14742733546849658929550704866981357761157900000000000000000000000 q16
     let q2033 := HeckeWeil.Money.scale 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 1 + q2032
     have q2034 := HeckeWeil.Money.payScale 147427335468496589295507048669813577611579 100000000000000000000000 q2031 (q2033 + q1994 + q2008 + q2029) q16 (HeckeWeil.Money.payLeft _ _ _ q2029 _ q2009)
     have q2035 := HeckeWeil.Money.payLeaf 147427335468496589295507048669813577613312 147427335468496589295507048669813577611579 q23
     have q2036 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q2035
     have q2037 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147496037211207591809834775284242429660626944
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721328047555029547449993875036607535164424192
       (Real.log 1)) _ q2036
     have q2038 := HeckeWeil.Money.payLeft _ _ _ q2008 _ (HeckeWeil.Money.payRight _ _ _ q2030 _ q2037)
     let q2039 := HeckeWeil.Money.scale 294854670936993178591014097339627155224891 q23 + HeckeWeil.Money.scale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q2040 := HeckeWeil.Money.payScale 147427335468496589295507048669813577611579 1 q2031
       (q2030 + (q2039 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147496037211207591809834775284242429660626944
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721328047555029547449993875036607535164424192
       (Real.log 1))) + q2008 + q2029) q23 (HeckeWeil.Money.payLeft _ _ _ q2029 _ q2038)
     have q2041 := HeckeWeil.Money.payLe _ _ _ _ _ _ q2034 q2040 (HeckeWeil.Money.flipEq _ _ q1971)
     have q2042 := HeckeWeil.Money.payLeaf 147427335468496589295507048669813577611579 147427335468496589295507048669813577613312 q23
     have q2043 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q2042
     have q2044 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147496037211207591809834775284242429660626944
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721328047555029547449993875036607535164424192
       (Real.log 1)) _ q2043
     have q2045 := HeckeWeil.Money.payLeft _ _ _ q2008 _ (HeckeWeil.Money.payRight _ _ _ q2030 _ q2044)
     have q2046 := HeckeWeil.Money.payLeaf 147427335468496589295507048669813577613312 147427335468496589295507048669813577613312 q40
     have q2047 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0))) _ q2046
     have q2048 := HeckeWeil.Money.payLeft _ _ _ (q2004 + q2006) _ q2047
     let q2049 := HeckeWeil.Money.scale 147427335468496589295507048669813577611579 q23
     let q2050 := q2049 + HeckeWeil.Money.scale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     let q2051 := q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147496037211207591809834775284242429660626944
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721328047555029547449993875036607535164424192
       (Real.log 1))
     let q2052 := q2030 + q2051
     have q2053 := HeckeWeil.Money.payRight _ _ _ q2052 _ (HeckeWeil.Money.payRight _ _ _ q2002 _ q2048)
     have q2054 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q2029 _ q2045) (HeckeWeil.Money.payLeft _ _ _ q2029 _ q2053) (HeckeWeil.Money.flipEq _ _ (Real.log_exp q23))
     let q2055 := HeckeWeil.Money.scale 294854670936993178591014097339627155226624 q40
     let q2056 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + q2055
     have q2057 := HeckeWeil.Money.payRight _ _ _ q2056 _ (@HeckeWeil.Money.payLeft 147427335468496589295507048669813577613312 _ q2004 q2006 q42 (@HeckeWeil.Money.payLeaf 0 147427335468496589295507048669813577613312 q42))
     have q2058 := HeckeWeil.Money.payRight _ _ _ q2052 _ (HeckeWeil.Money.payRight _ _ _ q2002 _ q2057)
     have q2059 := HeckeWeil.Money.payLeaf 294854670936993178591014097339627155226624 294854670936993178591014097339627155226624 q2005
     let q2060 := HeckeWeil.Money.scale 0 q42
     have q2061 := HeckeWeil.Money.payRight _ _ _ q2056 _ (HeckeWeil.Money.payRight _ _ _ q2060 _ q2059)
     have q2062 := HeckeWeil.Money.payRight _ _ _ q2052 _ (HeckeWeil.Money.payRight _ _ _ q2002 _ q2061)
     let q2063 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q2005
     let q2064 := q2060 + q2063
     let q2065 := q2056 + q2064
     let q2066 := q2002 + q2065
     let q2067 := q2052 + q2066
     have q2068 := HeckeWeil.Money.payScale 147427335468496589295507048669813577613312 2 (q2052 + (q2002 + (q2056 + (q2060 + q2006))) + q2029) (q2067 + q2029) q2005 (HeckeWeil.Money.payLeft _ _ _ q2029 _ q2062)
     have q2069 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q2029 _ q2058) q2068 (@HeckeWeil.Money.weakenEq q42 _ (@HeckeWeil.Money.DB.powLog q1 2))
     have q2070 := HeckeWeil.Money.payLeft _ _ _ q2026 _ (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 _ q2012 q2017 q319 (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 q451 q2010 q2011 q319
       (@HeckeWeil.Money.payLeaf 0 294854670936993178591014097339627155226624 q319)))
     have q2071 := HeckeWeil.Money.payRight _ _ _ q2067 _ (HeckeWeil.Money.payLeft _ _ _ q2028 _ q2070)
     have q2072 := HeckeWeil.Money.payLeft _ _ _ q2026 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q2017 q320 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q2011 _ q451 q320
       (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q320)))
     have q2073 := HeckeWeil.Money.payRight _ _ _ q2067 _ (HeckeWeil.Money.payLeft _ _ _ q2028 _ q2072)
     let q2074 := q451 + q2011 + q2017
     let q2075 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q320
     let q2076 := q451 + q2075 + q2017
     let q2077 := q2076 + q2026
     have q2078 := HeckeWeil.Money.payScale 294854670936993178591014097339627155226624 2 (q2067 + (q2074 + q2026 + q2028)) (q2067 + (q2077 + q2028)) q320 q2073
     have q2079 := HeckeWeil.Money.payLe _ _ _ _ _ _ q2071 q2078 q461
     have q2080 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q2041 q2054) (HeckeWeil.Money.stepLL _ _ _ q2069 q2079)
     have q2081 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248
       (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 11920928955078124 0))) _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q529 _ q2027 q375 (@HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q375))
     have q2082 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744 (Real.log
       (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q2081
     have q2083 := HeckeWeil.Money.payRight _ _ _ q2067 _ (HeckeWeil.Money.payRight _ _ _ q2077 _ q2082)
     have q2084 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 1) _
       (@HeckeWeil.Money.payLeft 11794186837479727143640563893585086209064960000000000 q1996 _ q1839 q15
       (@HeckeWeil.Money.payLeaf 14742733546849658929550704866981357761157900000000000000000000000 11794186837479727143640563893585086209064960000000000 q15))
     have q2085 := HeckeWeil.Money.payLeft _ _ _ q2066 _ (HeckeWeil.Money.payLeft _ _ _ q2051 _ q2084)
     let q2086 := q2027 + q529
     let q2087 := q2086 + (HeckeWeil.Money.scale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248
       (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 11920928955078124 0))) + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744
       (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     let q2088 := q2077 + q2087
     let q2089 := HeckeWeil.Money.scale 14742733546861453116388184594124998325051485086209064960000000000 q15 + q1839
     let q2090 := HeckeWeil.Money.scale 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 1 + q2089
     let q2091 := q2090 + q2051 + q2066 + q2088
     have q2092 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 20000000000 (q2067 + q2088) q2091 q15 (HeckeWeil.Money.payLeft _ _ _ q2088 _ q2085)
     have q2093 := HeckeWeil.Money.payLe _ _ _ _ _ _ q2083 q2092 q535
     have q2094 := HeckeWeil.Money.payLeft _ _ _ q2066 _
       (@HeckeWeil.Money.payLeft 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755621333523352408797953600320715934554842852360026634051223258050603242675805551397793789205345735229164391760249523756156923224166477182812173140822705817550967813030710988560395714247997469596012093238986939138229241528507698988725810126039036550446931871740971278943104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q2090 q2051 _
       (@HeckeWeil.Money.payLeft 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755621333523352408797953600320715934554842852360026634051223258050603242675805551397793789205345735229164391760249523756156923224166477182812173140822705817550967813030710988560395714247997469596012093238986939138229241528507698988725810126039036550446931871740971278943104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q2089 _
       (@HeckeWeil.Money.payLeaf 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755621333523352408797953600320715934554842852360026634051223258050603242675805551397793789205345735229164391760249523756156923224166477182812173140822705817550967813030710988560395714247997469596012093238986939138229241528507698988725810126039036550446931871740971278943104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
     let q2095 := HeckeWeil.Money.scale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 1 + q2089
     let q2096 := q2095 + q2051 + q2066
     let q2097 := q2096 + q2088
     have q2098 := HeckeWeil.Money.payScale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q2097 q2091 1
       (HeckeWeil.Money.payLeft _ _ _ q2088 _ q2094)
     have q2099 := HeckeWeil.Money.payLeaf 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q2100 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147496037211207591809834775284242429660626944
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721328047555029547449993875036607535164424192
       (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q2049 _ q2099)
     have q2101 := HeckeWeil.Money.payLeft _ _ _ q2066 _ (HeckeWeil.Money.payRight _ _ _ q2095 _ q2100)
     let q2102 := q2049 + HeckeWeil.Money.scale 5300582177250958104009802756913374942416694875832408073728838165417284671804552953041466319879551124266704670481759590720064143186910968570472005326810244651610120648535161110279558757841069147045832878352049904751231384644833295436562434628164541163510193562606142197712079142849599493919202418647797387827645848305701539797745162025207807310089386374348194255788620906496
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q2103 := HeckeWeil.Money.payScale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 1 q2097
       (q2095 + (q2102 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147496037211207591809834775284242429660626944
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721328047555029547449993875036607535164424192
       (Real.log 1))) + q2066 + q2088) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q2088 _ q2101)
     have q2104 := HeckeWeil.Money.payLe _ _ _ _ _ _ q2098 q2103 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have q2105 := HeckeWeil.Money.payLeaf 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248
       (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q2106 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0))) _ q2105
     have q2107 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744 (Real.log
       (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (HeckeWeil.Money.payRight _ _ _ q2086 _ q2106)
     have q2108 := HeckeWeil.Money.payRight _ _ _ q2096 _ (HeckeWeil.Money.payRight _ _ _ q2077 _ q2107)
     have q2109 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q2088 _ q2101) q2108 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
     have q2110 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721328047555029547449993875036607535164424192 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872583371441271150990121915286875844911552266240
       (Real.log 1)
     have q2111 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147496037211207591809834775284242429660626944
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q2110
     have q2112 := HeckeWeil.Money.payRight _ _ _ q2095 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2111)
     let q2113 := q2086 + (HeckeWeil.Money.scale 5300582177250958104009802756913374942416694875832408073728838165417284671804552953041466319879551124266704670481759590720064143186910968570472005326810244651610120648535161110279558757841069147045832878352049904751231384644833295436562434628164541163510193562606142197712079142849599493919202418647797387827645848305701539797745162025207807310089386374348194255788620906496
       (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)))
     let q2114 := q2113 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     have q2115 := HeckeWeil.Money.payLeft _ _ _ (q2077 + q2114) _ (HeckeWeil.Money.payLeft _ _ _ q2066 _ q2112)
     have q2116 := HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payZero 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872583371441271150990121915286875844911552266240 _) q2115
       (HeckeWeil.Money.flipEq _ _ Real.log_one)
     have q2117 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q2093 q2104) (HeckeWeil.Money.stepLL _ _ _ q2109 q2116)
     have q2118 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0))
     have q2119 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 5300582177250958104009802756913374942416694875832408073728838165417284671804552953041466319879551124266704670481759590720064143186910968570472005326810244651610120648535161110279558757841069147045832878352049904751231384644833295436562434628164541163510193562606142197712079142849599493919202418647797387827645848305701539797745162025207807310089386374348194255788620906496
       (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q2118
     have q2120 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ (HeckeWeil.Money.payRight _ _ _ q2086 _ q2119)
     let q2121 := q2095 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147496037211207591809834775284242429660626944
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304699488826180537571909161912452446716690432
       (Real.log 1)))
     let q2122 := q2121 + q2066
     have q2123 := HeckeWeil.Money.payRight _ _ _ q2122 _ (HeckeWeil.Money.payRight _ _ _ q2077 _ q2120)
     let q2124 := q2086 + (HeckeWeil.Money.scale 5300582177250958104009802756913374942416694875832408073728838165417284671804552953041466319879551124266704670481759590720064143186910968570472005326810244651610120648535161110279558757841069147045832878352049904751231384644833295436562434628164541163510193562606142197712079142849599493919202418647797387827645848305701539797745162025207807310089386374348194255788620906496
       (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)))
     let q2125 := q2124 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))
     let q2126 := q2077 + q2125
     have q2127 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 (q2122 + q2126) (q2122 + (q2077 + (q2113 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744 (Real.log
       (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) q2123
     have q2128 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))
     have q2129 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0))) _ q2128
     have q2130 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q2129
     have q2131 := HeckeWeil.Money.payRight _ _ _ q2077 _ (HeckeWeil.Money.payRight _ _ _ q2113 _ q2130)
     have q2132 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q2127 (HeckeWeil.Money.payRight _ _ _ q2122 _ q2131)
     have q2133 := HeckeWeil.Money.payRight _ _ _ q2002 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q2056 _ q2064 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q2055 _
       (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
     have q2134 := HeckeWeil.Money.payLeft _ _ _ q2126 _ (HeckeWeil.Money.payRight _ _ _ q2121 _ q2133)
     have q2135 := HeckeWeil.Money.payLe _ _ _ _ _ _ q2132 q2134 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99999999999999999999999 11920928955078124 1 8388607 rfl))
     have q2136 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175133932722348105905594648126806619580520202240 13563314863101686215186648477622849140424704
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q2137 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304109779484306551214727133717773192406237184
       (Real.log 1)) _ q2136
     have q2138 := HeckeWeil.Money.payRight _ _ _ q2095 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2137)
     let q2139 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + q2055 + q2064
     let q2140 := q2002 + q2139
     have q2141 := HeckeWeil.Money.payLeft _ _ _ q2126 _ (HeckeWeil.Money.payLeft _ _ _ q2140 _ q2138)
     let q2142 := q2095 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175133932722348105905594648126806619580520202240
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304109779484306551214727133717773192406237184
       (Real.log 1))) + q2140
     have q2143 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 23 (q2142 + q2126)
       (q2095 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147496037211207591809834775284242429660626944
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304109779484306551214727133717773192406237184
       (Real.log 1))) + q2140 + q2126) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q2141
     have q2144 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304109779484306551214727133717773192406237184 589709341873986357182028194679254310453248
       (Real.log 1)
     have q2145 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147496037211207591809834775284242429660626944
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q2144
     have q2146 := HeckeWeil.Money.payRight _ _ _ q2095 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2145)
     have q2147 := HeckeWeil.Money.payLeft _ _ _ q2126 _ (HeckeWeil.Money.payLeft _ _ _ q2140 _ q2146)
     have q2148 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2143 q2147) (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q2126 _ q2142 _
       (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q2125 _ q2077 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q2124 _ q2130))) (@HeckeWeil.Money.flipEq _ _ q1961)
     have q2149 := HeckeWeil.Money.payLeaf 0 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0))
     have q2150 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ q2149
     have q2151 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q2150
     have q2152 := HeckeWeil.Money.payRight _ _ _ q2077 _ (HeckeWeil.Money.payRight _ _ _ q2124 _ q2151)
     have q2153 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q2142 + (q2077 + (q2124 + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
       (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))))
       (q2142 + (q2077 + (q2124 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) (HeckeWeil.Money.payRight _ _ _ q2142 _ q2152)
     have q2154 := HeckeWeil.Money.payLeaf 1179418683747972714364056389358508620906496 589709341873986357182028194679254310453248 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0))
     have q2155 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13563314863101686215186648477622849140424704 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q2154
     have q2156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ q2155
     have q2157 := HeckeWeil.Money.payRight _ _ _ q2077 _ (HeckeWeil.Money.payRight _ _ _ q2124 _ q2156)
     have q2158 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q2153 (HeckeWeil.Money.payRight _ _ _ q2142 _ q2157)
     have q2159 := HeckeWeil.Money.payLe _ _ _ _ _ _ q2158 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q2142 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q2077 _
       (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q2124 q2113 _ _ (HeckeWeil.Money.payRight _ _ _ q2086 _ q2119)))) (@HeckeWeil.Money.flipEq _ _
       (@HeckeWeil.Money.LogConst.splitLog 11920928955078124 390624 2 78124 rfl))
     have q2160 := HeckeWeil.Money.payLeaf 0 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0))
     have q2161 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12383896179353713500822592088264340519518208 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q2160
     have q2162 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ q2161
     have q2163 := HeckeWeil.Money.payRight _ _ _ q2077 _ (HeckeWeil.Money.payRight _ _ _ q2113 _ q2162)
     have q2164 := HeckeWeil.Money.payScale 1179418683747972714364056389358508620906496 1 (q2142 + (q2077 + (q2113 + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 12383896179353713500822592088264340519518208 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (q2142 + (q2077 + (q2113 + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
       (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 12383896179353713500822592088264340519518208 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0))
       (HeckeWeil.Money.payRight _ _ _ q2142 _ q2163)
     have q2165 := HeckeWeil.Money.payLeaf 12383896179353713500822592088264340519518208 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have q2166 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0))) _ q2165
     have q2167 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ q2166
     have q2168 := HeckeWeil.Money.payRight _ _ _ q2077 _ (HeckeWeil.Money.payRight _ _ _ q2113 _ q2167)
     have q2169 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q2164 (HeckeWeil.Money.payRight _ _ _ q2142 _ q2168)
     have q2170 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 12383896179353713500822592088264340519518208 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0))) _ q2150
     have q2171 := HeckeWeil.Money.payRight _ _ _ q2077 _ (HeckeWeil.Money.payRight _ _ _ q2113 _ q2170)
     have q2172 := HeckeWeil.Money.payLe _ _ _ _ _ _ q2169 (HeckeWeil.Money.payRight _ _ _ q2142 _ q2171) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 390624 78124 1 4 rfl))
     have q2173 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q2135 q2148) (HeckeWeil.Money.stepLL _ _ _ q2159 q2172)
     have q2174 := HeckeWeil.Money.payLeaf 0 12383896179353713500822592088264340519518208 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have q2175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0))) _ q2174
     have q2176 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ q2175
     have q2177 := HeckeWeil.Money.payRight _ _ _ q2077 _ (HeckeWeil.Money.payRight _ _ _ q2113 _ q2176)
     let q2178 := q2095 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175133932722348105905594648126806619580520202240
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525302340651458684592143181049133735429474877440
       (Real.log 1)))
     let q2179 := q2178 + q2140
     let q2180 := q2113 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 12383896179353713500822592088264340519518208 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0))))
     let q2181 := q2077 + q2180
     have q2182 := HeckeWeil.Money.payScale 1769128025621959071546084584037762931359744 7 (q2179 + (q2077 + (q2113 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (q2179 + q2181) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q2179 _ q2177)
     have q2183 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525302340651458684592143181049133735429474877440 1769128025621959071546084584037762931359744
       (Real.log 1)
     have q2184 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175133932722348105905594648126806619580520202240
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q2183
     have q2185 := HeckeWeil.Money.payRight _ _ _ q2095 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2184)
     have q2186 := HeckeWeil.Money.payLeft _ _ _ q2181 _ (HeckeWeil.Money.payLeft _ _ _ q2140 _ q2185)
     have q2187 := HeckeWeil.Money.payLeaf 0 1769128025621959071546084584037762931359744 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0))
     have q2188 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q2187
     have q2189 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ q2188
     have q2190 := HeckeWeil.Money.payRight _ _ _ q2077 _ (HeckeWeil.Money.payRight _ _ _ q2113 _ q2189)
     have q2191 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2182 q2186) (HeckeWeil.Money.payRight _ _ _ q2179 _ q2190) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 78124 4 7 0 rfl))
     have q2192 := HeckeWeil.Money.payRight _ _ _ q2076 _ (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 _ q2023 q2025 q2021 (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 _ q2022 q2019 q2021
       (@HeckeWeil.Money.payLeaf 0 294854670936993178591014097339627155226624 q2021)))
     let q2193 := q2113 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0))))
     have q2194 := HeckeWeil.Money.payRight _ _ _ q2179 _ (HeckeWeil.Money.payLeft _ _ _ q2193 _ q2192)
     let q2195 := HeckeWeil.Money.scale 0 q2021
     let q2196 := q2019 + q2195
     let q2197 := q2196 + q2025
     have q2198 := HeckeWeil.Money.payLeft _ _ _ q2197 _ (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 _ _ q2017 q319 (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 q451 q2010 q2075 q319
       (@HeckeWeil.Money.payLeaf 0 294854670936993178591014097339627155226624 q319)))
     have q2199 := HeckeWeil.Money.payRight _ _ _ q2179 _ (HeckeWeil.Money.payLeft _ _ _ q2193 _ q2198)
     let q2200 := q2010 + q2075
     have q2201 := HeckeWeil.Money.payLeaf 294854670936993178591014097339627155226624 294854670936993178591014097339627155226624 q2014
     have q2202 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 294854670936993178591014097339627155226624 q2016) _ q2201
     have q2203 := HeckeWeil.Money.payLeft _ _ _ q2197 _ (HeckeWeil.Money.payRight _ _ _ q2200 _ q2202)
     have q2204 := HeckeWeil.Money.payRight _ _ _ q2179 _ (HeckeWeil.Money.payLeft _ _ _ q2193 _ q2203)
     have q2210 := fun (q2205 : 0 < q41) (q2206 : 0 ≤ q1) => have q2209 := (fun (q2207 : q1 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 1 q2206 q2207) q2205 :); (HeckeWeil.Money.refuteLe _ _ q2209 :)
     have q2213 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN (Nat.cast d) 1) (HeckeWeil.Money.DB.mulNN _ _ q786 q812)
     have q2214 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast j)) q881
     have q2215 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast j) q318
     have q2216 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q2214 q2215) (HeckeWeil.Money.NormLemma.rr (Nat.cast k))
     have q2217 := HeckeWeil.Money.NormLemma.tr _ _ _ q2216 (@HeckeWeil.Money.NormLemma.tr _ _ q2020 (@HeckeWeil.Money.NormLemma.tiass q318 _ _) (@HeckeWeil.Money.NormLemma.co₂ _ q318 q318 _ q2013 (@HeckeWeil.Money.NormLemma.rr q318)
       (@HeckeWeil.Money.NormLemma.ticomm _ _)))
     have q2218 := HeckeWeil.Money.Translate.r_eq _ _ _ _ q2217 (HeckeWeil.Money.NormLemma.rr q1)
     have q2219 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.Translate.yes _ _ q2218 rfl)
     have q2221 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q2218 rfl)
     have q2224 := HeckeWeil.Money.payLeft _ _ _ q2197 _ (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 q2017 _ q2200 q2016 (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 _ _ q2015 q2016
       (@HeckeWeil.Money.payLeaf 294854670936993178591014097339627155226624 294854670936993178591014097339627155226624 q2016)))
     have q2225 := HeckeWeil.Money.payRight _ _ _ q2179 _ (HeckeWeil.Money.payLeft _ _ _ q2193 _ q2224)
     let q2226 := q2015 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q2016
     let q2227 := q2200 + q2226
     have q2228 := HeckeWeil.Money.payRight _ _ _ q2227 _ (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 q2196 _ q2025 q324 (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 q2019 _ q2195 q324
       (@HeckeWeil.Money.payLeaf 294854670936993178591014097339627155226624 294854670936993178591014097339627155226624 q324)))
     have q2229 := HeckeWeil.Money.payRight _ _ _ q2179 _ (HeckeWeil.Money.payLeft _ _ _ q2193 _ q2228)
     have q2235 := fun (q2230 : 0 < q2020) (q2231 : 0 ≤ q318) => have q2234 := (fun (q2232 : q2013 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q2231 q2232) q2230 :); (HeckeWeil.Money.refuteLe _ _ q2234 :)
     let q2239 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q324
     let q2240 := q2239 + q2195
     have q2241 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261022608896768569887744608548268264704841883442587925275457078446117974147739193839307607337526927689792144082264948521285515967121714819745051413521263677304009446882333254658262242621569507645788197256056512051024482005675381859016529218000830578478158075478553535640988469017436471199566869812389518406963827496575054519956221780137956606283878557328078588160762623612157952 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q2242 := HeckeWeil.Money.payRight _ _ _ q2240 _ (HeckeWeil.Money.payLeft _ _ _ q2024 _ q2241)
     let q2243 := HeckeWeil.Money.scale 0 q371 + q529 + (HeckeWeil.Money.scale 5300582177250958104009802756913374942416694875832408073728838165417284671804552953041466319879551124266704670481759590720064143186910968570472005326810244651610120648535161110279558757841069147045832878352049904751231384644833295436562434628164541163510193562606142197712079142849599493919202418647797387827645848305701539797745162025207807310089386374348194255788620906496
       (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)))
     let q2244 := q2243 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0))))
     have q2245 := HeckeWeil.Money.payLeft _ _ _ q2244 _ (HeckeWeil.Money.payRight _ _ _ q2227 _ q2242)
     have q2246 := HeckeWeil.Money.payLeaf 0 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 q371
     have q2247 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 5300582177250958104009802756913374942416694875832408073728838165417284671804552953041466319879551124266704670481759590720064143186910968570472005326810244651610120648535161110279558757841069147045832878352049904751231384644833295436562434628164541163510193562606142197712079142849599493919202418647797387827645848305701539797745162025207807310089386374348194255788620906496
       (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 11920928955078124 0))) _ (HeckeWeil.Money.payLeft _ _ _ q529 _ q2246)
     have q2248 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q2247
     have q2249 := HeckeWeil.Money.payRight _ _ _ (q2227 + (q2240 + q2025)) _ q2248
     have q2250 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q2179 _ q2245) (HeckeWeil.Money.payRight _ _ _ q2179 _ q2249)
     have q2251 := HeckeWeil.Money.payLeaf 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 q370
     have q2252 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261022608896768569887744608548268264704841883442587925275457078446117974147739193839307607337526927689792144082264948521285515967121714819745051413521263677304009446882333254658262242621569507645788197256056512051024482005675381859016529218000830578478158075478553535640988469017436471199566869812389518406963827496575054519956221780137956606283878557328078588160762623612157952
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q2251
     have q2253 := HeckeWeil.Money.payRight _ _ _ q2227 _ (HeckeWeil.Money.payRight _ _ _ q2240 _ q2252)
     have q2254 := HeckeWeil.Money.payRight _ _ _ q2179 _ (HeckeWeil.Money.payLeft _ _ _ q2244 _ q2253)
     have q2255 := HeckeWeil.Money.payLe _ _ _ _ _ _ q2250 q2254 (@HeckeWeil.Money.flipEq q370 _ (@HeckeWeil.Money.DB.mulLogP _ q368 q1531))
     have q2258 := HeckeWeil.Money.payLeft _ _ _ (q779 + q2001) _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q1998 q295
       (@HeckeWeil.Money.payLeaf 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872580422894561781058336005145902448640000000000 589709341873986357182028194679254310453248 q295))
     have q2259 := HeckeWeil.Money.payRight _ _ _ q2178 _ (HeckeWeil.Money.payLeft _ _ _ q2139 _ q2258)
     let q2260 := HeckeWeil.Money.scale 5300582177250958104009802756913374942416694875832408073728838165417284671804552953041466319879551124266704670481759590720064143186910968570472005326810244651610120648535161110279558757841069147045832878352049904751231384644833295436562434628164541163510193562606142197712079142849599493919202418647797387827645848305701539797745162025207807310089386374348194255788620906496 q370
     let q2261 := HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261022608896768569887744608548268264704841883442587925275457078446117974147739193839307607337526927689792144082264948521285515967121714819745051413521263677304009446882333254658262242621569507645788197256056512051024482005675381859016529218000830578478158075478553535640988469017436471199566869812389518406963827496575054519956221780137956606283878557328078588160762623612157952
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q2260
     let q2262 := q2227 + (q2240 + q2261)
     let q2263 := q2262 + q2244
     have q2264 := HeckeWeil.Money.payLeft _ _ _ q2139 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q1999 q329 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q779 q2000 q2001 q329
       (@HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q329)))
     have q2265 := HeckeWeil.Money.payLeft _ _ _ q2263 _ (HeckeWeil.Money.payRight _ _ _ q2178 _ q2264)
     have q2266 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q2263 _ q2259) q2265
     have q2267 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q1580
     have q2268 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872580422894561781058336005145902448640000000000 q295) _ q2267
     have q2269 := HeckeWeil.Money.payLeft _ _ _ (q779 + q2001) _ q2268
     have q2270 := HeckeWeil.Money.payRight _ _ _ q2178 _ (HeckeWeil.Money.payLeft _ _ _ q2139 _ q2269)
     have q2279 := fun (q2271 : q943 = q369) (q2272 : q943 ≤ q15) (q2273 : 0 < q369) => have q2275 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q369 q943 q1173 q1175 (@HeckeWeil.Money.flipEq q943 q369 q2271))
       (@HeckeWeil.Money.payLe 1 _ _ _ q943 q15 q1175 (@HeckeWeil.Money.payLeft 1 _ _ _ q15 (@HeckeWeil.Money.payLeaf 1 1 q15)) q2272) :); have q2278 := (fun (q2274 : q15 ≤ 0) => have q2276 := (HeckeWeil.Money.stepTL _ _ _
       (@HeckeWeil.Money.payLt 0 _ _ _ _ q369 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payRight 1 _ _ _ q369 q1172) q2273) (@HeckeWeil.Money.payLe 1 _ _ _ q15 _ (@HeckeWeil.Money.payLeft 1 _ _ _ q15
       (@HeckeWeil.Money.payLeaf 1 1 q15)) (@HeckeWeil.Money.payZero 1 _) q2274) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q2275 q2276) :) :); (HeckeWeil.Money.refuteLe _ _ q2278 :)
     have q2280 := HeckeWeil.Money.protectCut _ q2279 (HeckeWeil.Money.DB.rpLog _ _ _ q972 q973) q1181 q1531
     have q2281 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q2280 q787)
     have q2282 := HeckeWeil.Money.payLe _ _ _ _ _ _ q2266 (HeckeWeil.Money.payLeft _ _ _ q2263 _ q2270) (HeckeWeil.Money.flipEq _ _ q2281)
     let q2283 := HeckeWeil.Money.scale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872580422894561781058336005145902448640000000000 q295 + q1998
     have q2284 := HeckeWeil.Money.payRight _ _ _ (q2283 + (q779 + q2001)) _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q2056 _ q2064 _
       (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q2055 _ (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
     have q2285 := HeckeWeil.Money.payLeft _ _ _ q2263 _ (HeckeWeil.Money.payRight _ _ _ q2178 _ q2284)
     have q2286 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q2285 (HeckeWeil.Money.payLeft _ _ _ q2263 _ q2270)
     have q2287 := HeckeWeil.Money.payLeft _ _ _ q2065 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q2283 q1569 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q2001 _ q779 q1569
       (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q1569)))
     have q2288 := HeckeWeil.Money.payLeft _ _ _ q2263 _ (HeckeWeil.Money.payRight _ _ _ q2178 _ q2287)
     have q2289 := HeckeWeil.Money.payLe _ _ _ _ _ _ q2286 q2288 (@HeckeWeil.Money.flipEq q1569 _ (@HeckeWeil.Money.DB.mulLogP _ q16 (@HeckeWeil.Money.DB.Same.pos q16 q23 q1769 (HeckeWeil.Money.DB.mulPP _ _ q2280 q787))))
     have q2290 := HeckeWeil.Money.payLeaf 31490997155297127906842047612840159991562240 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175102441725192808777687806079193779420528640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q2291 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525302340651458684592143181049133735429474877440
       (Real.log 1)) _ q2290
     have q2292 := HeckeWeil.Money.payRight _ _ _ q2095 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2291)
     let q2293 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q1569
     let q2294 := q2283 + (q779 + q2293)
     let q2295 := q2294 + q2065
     have q2296 := HeckeWeil.Money.payLeft _ _ _ q2263 _ (HeckeWeil.Money.payLeft _ _ _ q2295 _ q2292)
     let q2297 := q2050 + (HeckeWeil.Money.scale 31490997155297127906842047612840159991562240 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525302340651458684592143181049133735429474877440
       (Real.log 1))
     let q2298 := q2095 + q2297 + q2295 + q2263
     have q2299 := HeckeWeil.Money.payScale 3823270468299883225627382253976756305840085744253035252256807678460245724036751985748316733900426373915726260968591604963246118636936283043956645203441324310800589433254203902722774135882646519764097883022588685031152954884050500669113741831625125392768795963371470752472728051648496305558364918660621193762720948809030585892292776746574776490582445704967938918351731590957814689094020046105194651456822549599383172655910256617510244172519280877768780607919377942052864 10000 q2298
       (q2178 + q2295 + q2263) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q2296
     have q2300 := HeckeWeil.Money.payLeft _ _ _ q2295 _
       (@HeckeWeil.Money.payLeft 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 q2095 _ q2297 _
       (@HeckeWeil.Money.payLeft 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 _ _ q2089 _
       (@HeckeWeil.Money.payLeaf 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 _)))
     let q2301 := HeckeWeil.Money.scale 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755626634105529659756057610123472847929785269054902466459296986888768659960477355950746830671665614780288658464920005515747643288309664093780743612828032627795619423151359523721505993806755310665159139071865291188133992759892343822021246688473664714988095381934533885085302244559142849599493919202418647797387827645848305701539797745162025207807310089386374348194255788620906496 1 + q2089
     let q2302 := q2301 + q2297 + q2295 + q2263
     have q2303 := HeckeWeil.Money.payScale 3823270468299883225627382253976756305840085744253035252256807678460245724036751985748316733900426373915726260968591604963246118636936283043956645203441324310800589433254203902722774135882646519764097883022588685031152954884050500669113741831625125392768795963371470752472728051648496305558364918660621193762720948809030585892292776746574776490582445704967938918351731590957814689094020046105194651456822549599383172655910256617510244172519280877768780607919377942052864 6932 q2298 q2302 1
       (HeckeWeil.Money.payLeft _ _ _ q2263 _ q2300)
     have q2304 := HeckeWeil.Money.payLt _ _ _ _ _ _ q2299 q2303 HeckeWeil.Money.LogConst.upper
     have q2305 := HeckeWeil.Money.payLeaf 0 31490997155297127906842047612840159991562240 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q2306 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525302340651458684592143181049133735429474877440
       (Real.log 1)) _ q2305
     have q2307 := HeckeWeil.Money.payRight _ _ _ q2301 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2306)
     have q2308 := HeckeWeil.Money.payLeft _ _ _ q2263 _ (HeckeWeil.Money.payLeft _ _ _ q2295 _ q2307)
     let q2309 := q2301 + (q2050 + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525302340651458684592143181049133735429474877440
       (Real.log 1)))
     let q2310 := q2309 + q2295
     let q2311 := q2310 + q2263
     have q2312 := HeckeWeil.Money.payScale 3311356167749435111129552850982140903424 9510 q2311 q2302 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q2308
     have q2313 := HeckeWeil.Money.payLeaf 0 13563314863101686215186648477622849140424704 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have q2314 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0))) _ q2313
     have q2315 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ q2314
     have q2316 := HeckeWeil.Money.payRight _ _ _ q2262 _ (HeckeWeil.Money.payRight _ _ _ q2243 _ q2315)
     let q2317 := q2262 + (q2243 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
     have q2318 := HeckeWeil.Money.payScale 3311356167749435111129552850982140903424 4096 q2311 (q2310 + q2317) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q2310 _ q2316)
     have q2319 := HeckeWeil.Money.payLe _ _ _ _ _ _ q2312 q2318 q1960
     have q2320 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q2282 q2289) (HeckeWeil.Money.stepTL _ _ _ q2304 q2319)
     have q2321 := HeckeWeil.Money.payLeft _ _ _ q2317 _ (@HeckeWeil.Money.payRight 147427335468496589295507048669813577613312 _ q2295 q2309 q40 (@HeckeWeil.Money.payRight 147427335468496589295507048669813577613312 _ q2065 q2294 q40
       (@HeckeWeil.Money.payLeft 147427335468496589295507048669813577613312 q2003 q2056 q2064 q40 q2047)))
     have q2322 := HeckeWeil.Money.payRight _ _ _ q2294 _ (@HeckeWeil.Money.payRight 147427335468496589295507048669813577613312 q2064 _ q2003 q42 (@HeckeWeil.Money.payLeft 147427335468496589295507048669813577613312 q2060 q2004 q2063 q42
       (@HeckeWeil.Money.payLeaf 0 147427335468496589295507048669813577613312 q42)))
     have q2323 := HeckeWeil.Money.payLeft _ _ _ q2317 _ (HeckeWeil.Money.payRight _ _ _ q2309 _ q2322)
     let q2326 := q2309 + (q2294 + (q2003 + (q2004 + q2063)))
     have q2327 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q371 + q529) _ q2106
     have q2328 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744 (Real.log
       (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q2327
     have q2329 := HeckeWeil.Money.payRight _ _ _ q2326 _ (HeckeWeil.Money.payRight _ _ _ q2262 _ q2328)
     have q2330 := HeckeWeil.Money.payRight _ _ _ q2326 _
       (@HeckeWeil.Money.payRight 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 _ q2087 q2262 q371
       (@HeckeWeil.Money.payLeft 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 _ _ _ q371
       (@HeckeWeil.Money.payLeft 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 _ q2086 _ q371
       (HeckeWeil.Money.payLeft _ _ _ q529 _ q2246))))
     have q2331 := HeckeWeil.Money.payLe _ _ _ _ _ _ q2329 q2330 q1041
     have q2332 := HeckeWeil.Money.payRight _ _ _ q2309 _ (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 q2007 _ q2294 q2005 (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 _ _ q2003 q2005
       (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 q2006 q2063 q2004 q2005 q2059)))
     have q2333 := HeckeWeil.Money.payLeft _ _ _ (q2262 + q2087) _ q2332
     have q2334 := HeckeWeil.Money.payRight _ _ _ q2227 _ (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 q2240 _ q2261 q2021 (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 q2195 q2022 q2239 q2021
       (@HeckeWeil.Money.payLeaf 0 294854670936993178591014097339627155226624 q2021)))
     let q2335 := q2294 + q2007
     let q2336 := q2309 + q2335
     have q2337 := HeckeWeil.Money.payRight _ _ _ q2336 _ (HeckeWeil.Money.payLeft _ _ _ q2087 _ q2334)
     have q2339 := HeckeWeil.Money.payRight _ _ _ q2200 _ (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 _ _ q2015 q2016
       (@HeckeWeil.Money.payLeaf 294854670936993178591014097339627155226624 294854670936993178591014097339627155226624 q2016))
     let q2340 := q2239 + q2022 + q2261
     have q2341 := HeckeWeil.Money.payLeft _ _ _ q2087 _ (HeckeWeil.Money.payLeft _ _ _ q2340 _ q2339)
     have q2342 := HeckeWeil.Money.payLeft _ _ _ q2007 _ (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 _ _ q2283 q329 (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 q779 _ q2293 q329
       (@HeckeWeil.Money.payLeaf 0 294854670936993178591014097339627155226624 q329)))
     let q2343 := q2200 + q2017
     have q2344 := HeckeWeil.Money.payLeft _ _ _ (q2343 + q2340 + q2087) _ (HeckeWeil.Money.payRight _ _ _ q2309 _ q2342)
     have q2350 := fun (q2345 : 0 < q2013) (q2346 : @LE.le ℝ _ 0 (Nat.cast j)) => have q2349 := (fun (q2347 : @LE.le ℝ _ (Nat.cast k) 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q2347 q2346) q2345 :);
       (HeckeWeil.Money.refuteLe _ _ q2349 :)
     have q2356 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6932 1) _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast j))
     have q2357 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Nat.cast k) + (HeckeWeil.Money.scale 1 q2 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q2356
     have q2358 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q2 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast k))
     have q2359 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6932 1 + HeckeWeil.Money.scale 1 (Nat.cast j)) _ q2358
     let q2360 := HeckeWeil.Money.scale 6932 1 + HeckeWeil.Money.scale 0 (Nat.cast j)
     have q2361 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 1 1 q2)
     have q2362 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Nat.cast k)) _ q2361
     let q2364 := HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 0 (Nat.cast j)
     let q2365 := HeckeWeil.Money.scale 0 (Nat.cast k) + (q1544 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let q2366 := q2364 + q2365
     have q2367 := HeckeWeil.Money.payScale 1 6931 q2366 (q2360 + q2365) 1 (@HeckeWeil.Money.payLeft 6931 _ q2360 _ _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 6931 _)))
     have q2368 := HeckeWeil.Money.payScale 1 10000 q2366 (q2364 + (HeckeWeil.Money.scale 0 (Nat.cast k) + (q1544 + HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (@HeckeWeil.Money.payRight 10000 q2365 _ q2364 _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ q1544 _ q1907)))
     have q2370 := HeckeWeil.Money.payScale 1 6932 q2366 (HeckeWeil.Money.scale 6933 1 + HeckeWeil.Money.scale 0 (Nat.cast j) + q2365) 1 (@HeckeWeil.Money.payLeft 6932 q2364 _ q2365 _ (@HeckeWeil.Money.payLeft 6932 _ _ _ _
       (@HeckeWeil.Money.payLeaf 1 6932 _)))
     have q2376 := fun (q2351 : q2 = q2) (q2352 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q2353 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q2354 : @LE.le ℝ _ 1 (Nat.cast j)) => have q2363 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2357 q2359)
       (HeckeWeil.Money.payRight _ _ _ q2360 _ q2362) (HeckeWeil.Money.flipEq _ _ q2351) :); have q2369 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q2367 q2368 q2352 :); have q2371 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q2368 q2370 q2353 :);
       have q2372 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q2360 _ q2365 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 6932 1 _))) (@HeckeWeil.Money.payLeft 1 q2360 _ q2365 _ q2356) q2354 :);
       have q2375 := (fun (q2355 : q2 ≤ Nat.cast k) => have q2373 := (HeckeWeil.Money.stepLL _ _ _ q2372 (@HeckeWeil.Money.payLe 1 _ _ _ q2 _ (@HeckeWeil.Money.payRight 1 _ q2365 _ q2 q2362) q2359 q2355) :);
       have q2374 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q2363 q2369) (HeckeWeil.Money.stepTL _ _ _ q2371 q2373) :); (HeckeWeil.Money.crash _ q2374 :) :); (HeckeWeil.Money.refuteLe _ _ q2375 :)
     have q2377 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast j))
     have q2378 := HeckeWeil.Money.Translate.unitP _ q2377 (HeckeWeil.Money.Translate.yes _ _ q785 hj)
     have q2379 := HeckeWeil.Money.protectCut _ q2376 (HeckeWeil.Money.NormLemma.rr q2) HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper q2378
     have q2383 := HeckeWeil.Money.payRight _ _ _ q2343 _ (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 q2023 _ q2261 q324 (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 q2019 q2239 q2022 q324
       (@HeckeWeil.Money.payLeaf 294854670936993178591014097339627155226624 294854670936993178591014097339627155226624 q324)))
     let q2384 := HeckeWeil.Money.scale 294854670936993178591014097339627155226624 q329
     let q2385 := q2384 + q2293
     let q2386 := q2283 + q2385 + q2007
     have q2387 := HeckeWeil.Money.payRight _ _ _ (q2309 + q2386) _ (HeckeWeil.Money.payLeft _ _ _ q2087 _ q2383)
     have q2388 := HeckeWeil.Money.payLeft _ _ _ q2007 _ (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 q2385 _ q2283 q329 (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 q2384 q2000 q2293 q329
       (@HeckeWeil.Money.payLeaf 294854670936993178591014097339627155226624 294854670936993178591014097339627155226624 q329)))
     have q2389 := HeckeWeil.Money.payLeft _ _ _ (q2343 + (q2023 + q2261) + q2087) _ (HeckeWeil.Money.payRight _ _ _ q2309 _ q2388)
     have q2400 := fun (q2390 : q2 = q2) (q2391 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q2392 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q2393 : @LE.le ℝ _ 1 (Nat.cast k)) => have q2395 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q2360 _ q2365 _
       (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 6932 1 _))) (@HeckeWeil.Money.payRight 1 q2365 _ q2360 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast k)))) q2393 :); have q2399 := (fun
       (q2394 : q2 ≤ Nat.cast j) => have q2396 := (HeckeWeil.Money.stepLL _ _ _ q2395 (@HeckeWeil.Money.payLe 1 _ _ _ q2 _ (@HeckeWeil.Money.payRight 1 _ _ q2360 q2 (@HeckeWeil.Money.payRight 1 _ _ _ q2 q2361))
       (@HeckeWeil.Money.payLeft 1 q2360 _ _ _ q2356) q2394) :); have q2397 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ q2366 _ _ _ q2368 q2370 q2392) q2396 :); have q2398 := (HeckeWeil.Money.stepTT _ _ _
       (@HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q2 q2 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2357 q2359) (HeckeWeil.Money.payRight _ _ _ q2360 _ q2362) (@HeckeWeil.Money.flipEq q2 q2 q2390))
       (@HeckeWeil.Money.payLt 0 _ q2366 _ _ _ q2367 q2368 q2391)) q2397 :); (HeckeWeil.Money.crash _ q2398 :) :); (HeckeWeil.Money.refuteLe _ _ q2399 :)
     have q2401 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast k))
     have q2406 := HeckeWeil.Money.payRight _ _ _ q2343 _
       (@HeckeWeil.Money.payRight 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261022608896768569887744608548268264704841883442587925275457078446117974147739193839307607337526927689792144082264948521285515967121714819745051413521263677304009446882333254658262242621569507645788197256056512051024482005675381859016529218000830578478158075478553535640988469017436471199566869812389518406963827496575054519956221780137956606283878557328078588160762623612157952 _ q2261 q2023 _
       (@HeckeWeil.Money.payLeft 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261022608896768569887744608548268264704841883442587925275457078446117974147739193839307607337526927689792144082264948521285515967121714819745051413521263677304009446882333254658262242621569507645788197256056512051024482005675381859016529218000830578478158075478553535640988469017436471199566869812389518406963827496575054519956221780137956606283878557328078588160762623612157952 _ _ q2260 _
       (@HeckeWeil.Money.payLeaf 0 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261022608896768569887744608548268264704841883442587925275457078446117974147739193839307607337526927689792144082264948521285515967121714819745051413521263677304009446882333254658262242621569507645788197256056512051024482005675381859016529218000830578478158075478553535640988469017436471199566869812389518406963827496575054519956221780137956606283878557328078588160762623612157952 _)))
     let q2407 := q2000 + q2293
     let q2408 := q2283 + q2407 + q2007
     have q2409 := HeckeWeil.Money.payRight _ _ _ (q2309 + q2408) _ (HeckeWeil.Money.payLeft _ _ _ q2087 _ q2406)
     have q2410 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525302340651458684592143181049133735429474877440 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261022608896768569887744608548268264704841883442587925275457078446117974147739193839307607337526927689792144082264948521285515967121714819745051413521263677304009446882333254658262242621569507645788197256056512051024482005675381859016529218000830578478158075478553535640988469017436471199566869812389518406963827496575054519956221780137956606283878557328078588160762623612157952
       (Real.log 1)
     have q2411 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q2410
     have q2412 := HeckeWeil.Money.payRight _ _ _ q2301 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2411)
     let q2413 := q2023 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q2260)
     have q2414 := HeckeWeil.Money.payLeft _ _ _ (q2343 + q2413 + q2087) _ (HeckeWeil.Money.payLeft _ _ _ q2408 _ q2412)
     have q2415 := HeckeWeil.Money.Bridge.cmpLt _ _ _ q1140 _ _ _ (HeckeWeil.Money.Bridge.right 1) q1530 q1157
     have q2416 := HeckeWeil.Money.payLt _ _ _ _ _ _ q2409 q2414 q2415
     have q2417 := HeckeWeil.Money.payLeft _ _ _ q2087 _
       (@HeckeWeil.Money.payRight 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 _ q2413 q2343 q370
       (@HeckeWeil.Money.payRight 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 _ _ q2023 q370
       (@HeckeWeil.Money.payRight 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 q2024 q2260 _ q370 q2251)))
     let q2418 := q2301 + (q2050 + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 76465409365997664512547645079535126116801714885060705045136153569204914480735039714966334678008522050518375714390733593226899293442784626183580051682958987885730401365580150192231568256141373734930708554869200378802161751998386616550458673299047854164852670503885315044477634764801896856360723440344991376151953715242735408551328494998436289321497479661150669677424174650114015791998627658827197684611315482638998414741452241305440297257742563149471259637294498053087035392
       (Real.log 1)))
     have q2419 := HeckeWeil.Money.payRight _ _ _ (q2418 + q2408) _ q2417
     have q2420 := HeckeWeil.Money.payLeft _ _ _ q2007 _
       (@HeckeWeil.Money.payLeft 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 q2283 _ q2407 q295
       (@HeckeWeil.Money.payLeft 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 _ _ q1998 q295
       (@HeckeWeil.Money.payLeaf 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872580422894561781058336005145902448640000000000 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 q295)))
     let q2421 := q2023 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q2024)
     have q2422 := HeckeWeil.Money.payLeft _ _ _ (q2343 + q2421 + q2087) _ (HeckeWeil.Money.payRight _ _ _ q2418 _ q2420)
     have q2423 := HeckeWeil.Money.payLe _ _ _ _ _ _ q2419 q2422 (@HeckeWeil.Money.Bridge.cmpLe _ q369 q370 (HeckeWeil.Money.Bridge.right q369) _ q15 q295 (HeckeWeil.Money.Bridge.right q15) q1531 q1182)
     have q2424 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q320
     have q2425 := HeckeWeil.Money.payLeft _ _ _ q2017 _ (HeckeWeil.Money.payRight _ _ _ q2010 _ q2424)
     have q2426 := HeckeWeil.Money.payLeft _ _ _ q2087 _ (HeckeWeil.Money.payLeft _ _ _ q2421 _ q2425)
     let q2427 := HeckeWeil.Money.scale 5300582177250958104009802756913374942416694875832408073728838165417284671804552953041466319879551124266704670481759590720064143186910968570472005326810244651610120648535161110279558757841069147045832878352049904751231384644833295436562434628164541163510193562606142197712079142849599493919202418647797387827645848305701539797745161435498465436103029192319999576534310453248 q295 + q1998
     let q2428 := q2427 + q2407 + q2007
     have q2429 := HeckeWeil.Money.payRight _ _ _ (q2418 + q2428) _ q2426
     have q2435 := fun (q2430 : 0 < q2020) (q2431 : 0 ≤ q2013) => have q2434 := (fun (q2432 : q318 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q2432 q2431) q2430 :); (HeckeWeil.Money.refuteLe _ _ q2434 :)
     have q2440 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721328047555029547449993875036607535164424192 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652718969210187533602021265762257890517922611200
       (Real.log 1)
     have q2441 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q2440
     have q2442 := HeckeWeil.Money.payRight _ _ _ q2301 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2441)
     let q2443 := q2018 + q2421 + q2028
     have q2444 := HeckeWeil.Money.payLeft _ _ _ q2443 _ (HeckeWeil.Money.payLeft _ _ _ q2428 _ q2442)
     have q2445 := HeckeWeil.Money.payLeaf 0 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652718969210187533602021265762257890517922611200
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q2446 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721328047555029547449993875036607535164424192
       (Real.log 1)) _ q2445
     have q2447 := HeckeWeil.Money.payRight _ _ _ q2301 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2446)
     have q2448 := HeckeWeil.Money.payLeft _ _ _ q2443 _ (HeckeWeil.Money.payLeft _ _ _ q2428 _ q2447)
     let q2449 := q2301 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652718969210187533602021265762257890517922611200
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721328047555029547449993875036607535164424192
       (Real.log 1))) + q2428
     have q2450 := HeckeWeil.Money.payScale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652718969210187533602021265762257890517922611200 1
       (q2301 + (q2050 + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721328047555029547449993875036607535164424192
       (Real.log 1))) + q2428 + q2443) (q2449 + q2443) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q2448
     have q2451 := HeckeWeil.Money.payRight _ _ _ q2018 _
       (@HeckeWeil.Money.payRight 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652718969210187533602021265762257890517922611200 _ q2025 q2023 _
       (@HeckeWeil.Money.payLeft 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652718969210187533602021265762257890517922611200 _ _ q2024 _
       (@HeckeWeil.Money.payLeaf 0 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652718969210187533602021265762257890517922611200 _)))
     have q2452 := HeckeWeil.Money.payRight _ _ _ q2449 _ (HeckeWeil.Money.payLeft _ _ _ q2028 _ q2451)
     have q2453 := HeckeWeil.Money.payLt _ _ _ _ _ _ q2444 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2450 q2452) q1209
     have q2454 := HeckeWeil.Money.payLeft _ _ _ q2407 _
       (@HeckeWeil.Money.payLeft 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872580422894561781058336005145902448640000000000 _ _ q1998 q295
       (@HeckeWeil.Money.payLeaf 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872580422894561781058336005145902448640000000000 q295))
     let q2455 := q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175072013241451337338090535166365297877922611200
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721328047555029547449993875036607535164424192
       (Real.log 1))
     let q2456 := HeckeWeil.Money.scale 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581602313245529031050369202291807148620906496 1 + q2089 + q2455
     have q2457 := HeckeWeil.Money.payRight _ _ _ q2456 _ (HeckeWeil.Money.payLeft _ _ _ q2007 _ q2454)
     have q2458 := HeckeWeil.Money.payLeft _ _ _ q2428 _
       (@HeckeWeil.Money.payLeft 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872580422894561781058336005145902448640000000000 _ q2301 q2455 _
       (@HeckeWeil.Money.payLeft 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872580422894561781058336005145902448640000000000 _ _ q2089 _
       (@HeckeWeil.Money.payLeaf 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581602313245529031050369202291807148620906496 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872580422894561781058336005145902448640000000000 _)))
     have q2459 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q2029 _ q2457) (HeckeWeil.Money.payLeft _ _ _ q2029 _ q2458)
     have q2460 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652718969210187533602021265762257890517922611200 2713898074752490549253019011539647970517347776426192933749165140693649751963931111957230755778330175624552791286660910448672841311698415908081666727326845261624381772050002488463134084014627403287466433716249551232630468938154647263519966529620245075717219104054344805228584521138994940886631638347672262567754674332519188376445522353044031263803736069269404107407360000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q2461 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721328047555029547449993875036607535164424192
       (Real.log 1)) _ q2460
     have q2462 := HeckeWeil.Money.payRight _ _ _ q2301 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2461)
     have q2463 := HeckeWeil.Money.payLeft _ _ _ q2029 _ (HeckeWeil.Money.payLeft _ _ _ q2428 _ q2462)
     let q2464 := q2449 + q2029
     have q2465 := HeckeWeil.Money.payScale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872580422894561781058336005145902448640000000000 1024 q2464
       (q2301 + q2455 + q2428 + q2029) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q2463
     have q2466 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q2459 (HeckeWeil.Money.payNeg _ _ _ _ q2465)
     let q2467 := q1999 + q2407 + q2007
     let q2468 := q295 + 1 + -HeckeWeil.Money.scale 1024 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q2469 := HeckeWeil.Money.payScale 14742733546837864742713225139837717197264314913790935040000000000 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216
       (q2456 + q2467 + q2029) q2464 q2468 q2466
     have q2470 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581602313245529031050369202291807148620906496 1) _
       (@HeckeWeil.Money.payLeft 14742733546837864742713225139837717197264314913790935040000000000 _ _ q1839 q15
       (@HeckeWeil.Money.payLeaf 14742733546861453116388184594124998325051485086209064960000000000 14742733546837864742713225139837717197264314913790935040000000000 q15))
     have q2471 := HeckeWeil.Money.payLeft _ _ _ q2467 _ (HeckeWeil.Money.payLeft _ _ _ q2455 _ q2470)
     have q2472 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q15) 1024 q2280
     have q2473 := HeckeWeil.Money.payLe _ _ _ _ _ _ q2469 (HeckeWeil.Money.payLeft _ _ _ q2029 _ q2471) q2472
     have q2474 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581602313245529031050369202291807148620906496 1) _
       (@HeckeWeil.Money.payLeft 14742733546849658929550704866981357761157900000000000000000000000 q1996 _ q1839 q15
       (@HeckeWeil.Money.payLeaf 14742733546849658929550704866981357761157900000000000000000000000 14742733546849658929550704866981357761157900000000000000000000000 q15))
     have q2475 := HeckeWeil.Money.payLeft _ _ _ q2467 _ (HeckeWeil.Money.payLeft _ _ _ q2455 _ q2474)
     have q2476 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581602313245529031050369202291807148620906496 1) _
       (HeckeWeil.Money.payRight _ _ _ q1996 _ q1995)
     have q2477 := HeckeWeil.Money.payLeft _ _ _ q2467 _ (HeckeWeil.Money.payLeft _ _ _ q2455 _ q2476)
     have q2483 := fun (q2478 : q295 < q1580) (q2479 : 0 < q16) => have q2482 := (fun (q2480 : q16 ≤ q15) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q16 q1580 (@HeckeWeil.Money.Bridge.right q16) _ q15 q295
       (HeckeWeil.Money.Bridge.right q15) q2479 q2480) q2478 :); (HeckeWeil.Money.refuteLe _ _ q2482 :)
     let q2488 := q295 + q329
     let q2491 := HeckeWeil.Money.scale 1 q1580
     let q2492 := HeckeWeil.Money.scale 1 q2016 + HeckeWeil.Money.scale 1 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let q2493 := q2491 + HeckeWeil.Money.scale 1 q329 + q2492
     have q2494 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q295) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))
     have q2495 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q2494
     let q2497 := q2491 + q779 + q2492
     have q2498 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 1 q295)
     have q2499 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q2498
     have q2500 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 2 (Real.log 1) + HeckeWeil.Money.scale 1 q295)) _ (@HeckeWeil.Money.payLeft 1 _ _ q2492 q329
       (@HeckeWeil.Money.payRight 1 q779 _ q2491 q329 (@HeckeWeil.Money.payLeaf 0 1 q329)))
     have q2501 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q2497 _ q2499) q2500
     let q2502 := HeckeWeil.Money.scale 0 q295
     let q2503 := HeckeWeil.Money.scale 2 (Real.log 1) + q2502
     let q2504 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q2503
     have q2505 := HeckeWeil.Money.payRight _ _ _ q2504 _ (@HeckeWeil.Money.payLeft 1 _ _ q2492 q1580 (@HeckeWeil.Money.payLeft 1 q2491 _ q779 q1580 (@HeckeWeil.Money.payLeaf 1 1 q1580)))
     have q2507 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 1 q2016)
     let q2508 := HeckeWeil.Money.scale 2 q1580
     let q2509 := q2508 + q779
     have q2510 := HeckeWeil.Money.payRight _ _ _ q2504 _ (HeckeWeil.Money.payRight _ _ _ q2509 _ q2507)
     have q2511 := HeckeWeil.Money.payRight _ _ _ q2508 _ (HeckeWeil.Money.payLeaf 0 1 q329)
     have q2512 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q2016 + HeckeWeil.Money.scale 1 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q2511
     let q2515 := HeckeWeil.Money.scale 1 (Real.log 1) + q2502
     let q2516 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q2515
     let q2517 := q2508 + HeckeWeil.Money.scale 1 q329 + (HeckeWeil.Money.scale 0 q2016 + HeckeWeil.Money.scale 1 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
     let q2518 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q2515
     have q2519 := HeckeWeil.Money.payScale 1 1 (q2516 + q2517) (q2518 + q2517) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
     have q2520 := HeckeWeil.Money.payLeaf 1 1 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q2521 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2016) _ q2520
     have q2522 := HeckeWeil.Money.payRight _ _ _ (q2508 + HeckeWeil.Money.scale 1 q329) _ q2521
     have q2523 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q2519 (HeckeWeil.Money.payRight _ _ _ q2518 _ q2522)
     have q2525 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q329) _ (HeckeWeil.Money.payLeaf 1 1 q1580)
     have q2526 := HeckeWeil.Money.payRight _ _ _ q2516 _ (HeckeWeil.Money.payLeft _ _ _ q2492 _ q2525)
     have q2531 := fun (q2484 : HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < q2016) (q2485 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q2486 : q2016 < q329) (q2487 : q1580 = q2488) (q2489 : Real.log 1 = 0) => have q2496 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payZero 1 _) (HeckeWeil.Money.payLeft _ _ _ q2493 _ q2495) (HeckeWeil.Money.flipEq _ _ q2489) :); have q2506 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2501 q2505 (HeckeWeil.Money.flipEq _ _ q2487) :);
       have q2513 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q2510 (HeckeWeil.Money.payRight _ _ _ q2504 _ q2512) q2486 :); have q2514 := (HeckeWeil.Money.stepLT _ _ _ q2496 (HeckeWeil.Money.stepLT _ _ _ q2506 q2513) :);
       have q2524 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q2504 _ _ (@HeckeWeil.Money.payRight 1 _ q2503 _ _ (@HeckeWeil.Money.payLeft 1 _ _ q2502 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))))) q2523 q2485 :);
       have q2530 := (fun (q2490 : q1580 ≤ q295) => have q2527 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2526 (@HeckeWeil.Money.payLeft 1 q2516 _ q2493 q295 (@HeckeWeil.Money.payRight 1 q2515 _ _ q295
       (@HeckeWeil.Money.payRight 1 q2502 _ _ q295 (HeckeWeil.Money.payLeaf 0 1 q295)))) q2490 :); have q2528 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q2016 q2523 (@HeckeWeil.Money.payRight 1 q2517 _ q2516 q2016
       (@HeckeWeil.Money.payRight 1 _ q2492 _ q2016 q2507)) q2484) q2527 :); have q2529 := (HeckeWeil.Money.stepTT _ _ _ q2514 (HeckeWeil.Money.stepTT _ _ _ q2524 q2528) :); (HeckeWeil.Money.crash _ q2529 :) :);
       (HeckeWeil.Money.refuteLe _ _ q2530 :)
     let q2537 := HeckeWeil.Money.scale 6932 1 + HeckeWeil.Money.scale 3466 (Nat.cast k)
     let q2538 := q2537 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 3068 (Real.log 1) + HeckeWeil.Money.scale 3068 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
     let q2539 := q2537 + (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 3068 (Real.log 1) + HeckeWeil.Money.scale 3068 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
     have q2540 := HeckeWeil.Money.payScale 1 10000 q2538 q2539 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 10000 _)))
     let q2541 := HeckeWeil.Money.scale 13864 1 + HeckeWeil.Money.scale 3466 (Nat.cast k)
     have q2542 := HeckeWeil.Money.payScale 1 6932 q2538 (q2541 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 3068 (Real.log 1) + HeckeWeil.Money.scale 3068 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))))) 1 (@HeckeWeil.Money.payLeft 6932 q2537 _ _ _ (@HeckeWeil.Money.payLeft 6932 _ _ _ _ (@HeckeWeil.Money.payLeaf 6932 6932 _)))
     have q2544 := HeckeWeil.Money.payLeaf 0 3068 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q2545 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3068 (Real.log 1)) _ q2544
     have q2546 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q2545
     have q2547 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 3068 3068 (Real.log 1))
     have q2548 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q2547
     have q2550 := HeckeWeil.Money.payScale 3068 1 (q2541 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 3068 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))))) (q2541 + (HeckeWeil.Money.scale 3068 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 3068 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payRight 3068 _ _ q2541 _ (@HeckeWeil.Money.payLeft 3068 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 3068 _)))
     have q2551 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q2550 (@HeckeWeil.Money.payRight 3068 _ _ q2541 _ (@HeckeWeil.Money.payRight 3068 _ _ _ _ q2545))
     have q2553 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3466 (Nat.cast k)) _ (HeckeWeil.Money.payLeaf 6932 3466 1)
     have q2554 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3068 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 3068 (Real.log 1) + HeckeWeil.Money.scale 3068 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))))) _ q2553
     have q2555 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3466 (Nat.cast k)) _ (HeckeWeil.Money.payLeaf 10398 3466 1)
     have q2556 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3068 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 3068 (Real.log 1) + HeckeWeil.Money.scale 3068 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))))) _ q2555
     have q2558 := HeckeWeil.Money.payScale 3466 2 (q2537 + (HeckeWeil.Money.scale 3068 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 3068 (Real.log 1) + HeckeWeil.Money.scale 3068 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))))) q2539 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payRight 6932 _ _ q2537 _ (@HeckeWeil.Money.payLeft 6932 _ _ _ _ (@HeckeWeil.Money.payLeaf 3068 6932 _)))
     have q2563 := fun (q2532 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q2533 : Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1)
       (q2534 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q2535 : @LE.le ℝ _ (1 + 1) (Nat.cast k)) =>
       have q2543 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q2540 q2542 q2532 :); have q2549 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q2541 _ q2546) (HeckeWeil.Money.payRight _ _ _ q2541 _ q2548) q2533 :);
       have q2552 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q2541 _ q2548) q2551 q2534 :); have q2557 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2554 q2556)
       (@HeckeWeil.Money.payLeft 3466 q2537 _ _ _ (@HeckeWeil.Money.payRight 3466 _ _ _ _ (@HeckeWeil.Money.payLeaf 3466 3466 _))) q2535 :); have q2562 := (fun (q2536 : Nat.cast k ≤ HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) => have q2559 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 3466 q2537 _ _ _ (@HeckeWeil.Money.payRight 3466 _ _ _ _ (@HeckeWeil.Money.payLeaf 3466 3466 _))) q2558 q2536 :);
       have q2560 := (HeckeWeil.Money.stepTL _ _ _ q2552 (HeckeWeil.Money.stepLL _ _ _ q2557 q2559) :); have q2561 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q2543 q2549) q2560 :); (HeckeWeil.Money.crash _ q2561 :) :);
       (HeckeWeil.Money.refuteLe _ _ q2562 :)
     have q2568 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 1) _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast j))
     have q2569 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast k) + HeckeWeil.Money.scale 1 q2) _ q2568
     have q2570 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q2) _ (HeckeWeil.Money.payLeaf 1 1 (Nat.cast k))
     have q2571 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 1 (Nat.cast j)) _ q2570
     have q2573 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Nat.cast j)) _ (HeckeWeil.Money.payLeaf 0 1 1)
     have q2574 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast k) + q1544) _ q2573
     have q2575 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast j))
     have q2576 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast k) + q1544) _ q2575
     have q2578 := HeckeWeil.Money.payScale 1 2 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 1 (Nat.cast j) + (HeckeWeil.Money.scale 1 (Nat.cast k) + HeckeWeil.Money.scale 1 q2)) (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 1
       (Nat.cast j) + (HeckeWeil.Money.scale 3 (Nat.cast k) + HeckeWeil.Money.scale 1 q2)) (Nat.cast k) (@HeckeWeil.Money.payRight 2 _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 2 _)))
     have q2580 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q2) _ (HeckeWeil.Money.payLeaf 2 1 (Nat.cast k))
     have q2581 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 1 (Nat.cast j)) _ q2580
     have q2582 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast j)) _ (HeckeWeil.Money.payLeaf 0 1 1)
     have q2583 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Nat.cast k) + HeckeWeil.Money.scale 1 q2) _ q2582
     have q2587 := fun (q2564 : q2 = q2) (q2565 : @LE.le ℝ _ 1 (Nat.cast j)) (q2566 : q2 < HeckeWeil.Money.scale 2 (Nat.cast k)) => have q2572 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2569 q2571)
       (@HeckeWeil.Money.payRight 1 _ _ q2364 q2 q1122) (HeckeWeil.Money.flipEq _ _ q2564) :); have q2577 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2574 q2576 q2565 :); have q2579 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 1 _ _ _ q2 q1122) q2578 q2566 :); have q2586 := (fun (q2567 : @LE.le ℝ _ (Nat.cast k) 1) => have q2584 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2581 q2583 q2567 :); have q2585 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.stepLL _ _ _ q2572 q2577) (HeckeWeil.Money.stepTL _ _ _ q2579 q2584) :); (HeckeWeil.Money.crash _ q2585 :) :); (HeckeWeil.Money.refuteLe _ _ q2586 :)
     let q2589 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q2016
     have q2592 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right (Nat.cast k)) 1
     have q2595 := fun (q2588 : q329 < q2589) (q2590 : @LT.lt ℝ _ 0 (Nat.cast k)) => have q2594 := (fun (q2591 : HeckeWeil.Money.scale 2 (Nat.cast k) ≤ q2) => have q2593 := (HeckeWeil.Money.Bridge.cmpLe _ (HeckeWeil.Money.scale 2
       (Nat.cast k)) _ q2592 _ _ _ (HeckeWeil.Money.Bridge.right q2) q2590 q2591 :); (HeckeWeil.Money.absurdLe _ _ q2593 q2588 :) :); (HeckeWeil.Money.refuteLe _ _ q2594 :)
     let q2600 := q1569 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let q2631 := q1993 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147790891882144584988425789381582056815853568
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721622902225966540628584889133947162319650816
       (Real.log 1))
     let q2632 := HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652719264064858470595199856776355230145077837824
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q2024
     let q2633 := q2023 + q2632
     let q2634 := q2018 + q2633 + q2028
     let q2635 := q2030 + q2631 + q2008 + q2634
     let q2636 := q2033 + q2631
     have q2637 := HeckeWeil.Money.payScale 147427335468496589295507048669813577611579 100000000000000000000000 q2635 (q2636 + q2008 + q2634) q16
       (@HeckeWeil.Money.payLeft 14742733546849658929550704866981357761157900000000000000000000000 _ _ _ q16 (@HeckeWeil.Money.payLeft 14742733546849658929550704866981357761157900000000000000000000000 _ _ q2008 q16
       (@HeckeWeil.Money.payLeft 14742733546849658929550704866981357761157900000000000000000000000 q2030 q2033 _ q16 q1997)))
     have q2638 := HeckeWeil.Money.payLeft _ _ _ q2634 _ (@HeckeWeil.Money.payLeft 147427335468496589295507048669813577611579 _ _ q2008 q23 (@HeckeWeil.Money.payRight 147427335468496589295507048669813577611579 q2631 _ q2030 q23
       (@HeckeWeil.Money.payLeft 147427335468496589295507048669813577611579 q1993 q2039 _ q23 q2036)))
     have q2639 := HeckeWeil.Money.payScale 147427335468496589295507048669813577611579 1 q2635
       (q2030 + (q2039 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147790891882144584988425789381582056815853568
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721622902225966540628584889133947162319650816
       (Real.log 1))) + q2008 + q2634) q23 q2638
     have q2641 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147790891882144584988425789381582056815853568
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721622902225966540628584889133947162319650816
       (Real.log 1)) _ q2043
     have q2642 := HeckeWeil.Money.payLeft _ _ _ q2008 _ (HeckeWeil.Money.payRight _ _ _ q2030 _ q2641)
     let q2644 := q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147790891882144584988425789381582056815853568
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721622902225966540628584889133947162319650816
       (Real.log 1))
     have q2645 := HeckeWeil.Money.payRight _ _ _ (q2030 + q2644) _ (HeckeWeil.Money.payRight _ _ _ q2002 _ q2057)
     let q2646 := q2030 + q2644 + q2066
     have q2647 := HeckeWeil.Money.payScale 147427335468496589295507048669813577613312 2 (q2030 + q2644 + (q2002 + (q2056 + (q2060 + q2006))) + q2634) (q2646 + q2634) q2005
       (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 _ _ q2634 q2005 (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 _ q2066 _ q2005 (HeckeWeil.Money.payRight _ _ _ q2002 _ q2061)))
     have q2649 := HeckeWeil.Money.payLeft _ _ _ q2633 _ (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 _ q2012 q2017 q319 (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 q451 q2010 q2011 q319
       (@HeckeWeil.Money.payLeaf 0 294854670936993178591014097339627155226624 q319)))
     have q2650 := HeckeWeil.Money.payRight _ _ _ q2646 _ (HeckeWeil.Money.payLeft _ _ _ q2028 _ q2649)
     have q2651 := HeckeWeil.Money.payLeft _ _ _ q2633 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q2017 q320 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q2011 q2075 q451 q320 q2424))
     have q2652 := HeckeWeil.Money.payRight _ _ _ q2646 _ (HeckeWeil.Money.payLeft _ _ _ q2028 _ q2651)
     let q2653 := q2076 + q2633
     have q2654 := HeckeWeil.Money.payScale 294854670936993178591014097339627155226624 2 (q2646 + (q2074 + q2633 + q2028)) (q2646 + (q2653 + q2028)) q320 q2652
     let q2657 := q2653 + q2087
     let q2658 := q2090 + q2644 + q2066 + q2657
     have q2659 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 20000000000 (q2646 + q2657) q2658 q15 (@HeckeWeil.Money.payLeft 11794186837479727143640563893585086209064960000000000 q2646 _ _ q15
       (@HeckeWeil.Money.payLeft 11794186837479727143640563893585086209064960000000000 _ _ q2066 q15 (@HeckeWeil.Money.payLeft 11794186837479727143640563893585086209064960000000000 q2030 q2090 q2644 q15 q2084)))
     have q2661 := HeckeWeil.Money.payLeaf 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755621333523352408797953600320715934554842852360026634051223258050603242675805551397793789205345735229164391760249523756156923224166477182812173140822705817550967813030710988560395714247997469596012093238986939138229241528507698988725810126039036550446931871740971278943104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q2662 := HeckeWeil.Money.payLeft _ _ _ q2644 _ (HeckeWeil.Money.payLeft _ _ _ q2089 _ q2661)
     have q2663 := HeckeWeil.Money.payLeft _ _ _ q2657 _ (HeckeWeil.Money.payLeft _ _ _ q2066 _ q2662)
     let q2664 := q2095 + q2644 + q2066 + q2657
     have q2665 := HeckeWeil.Money.payScale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q2664 q2658 1 q2663
     have q2666 := HeckeWeil.Money.payLeft _ _ _ q2657 _
       (@HeckeWeil.Money.payLeft 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 _ _ q2066 _
       (@HeckeWeil.Money.payRight 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 q2644 _ q2095 _
       (@HeckeWeil.Money.payLeft 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 q2050 q2102 _ _
       (HeckeWeil.Money.payRight _ _ _ q2049 _ q2099))))
     have q2667 := HeckeWeil.Money.payScale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 1 q2664
       (q2095 + (q2102 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147790891882144584988425789381582056815853568
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721622902225966540628584889133947162319650816
       (Real.log 1))) + q2066 + q2657) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q2666
     have q2669 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721622902225966540628584889133947162319650816 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872583371441271150990121915286875844911552266240
       (Real.log 1)
     have q2670 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147790891882144584988425789381582056815853568
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q2669
     have q2671 := HeckeWeil.Money.payRight _ _ _ q2095 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2670)
     have q2672 := HeckeWeil.Money.payLeft _ _ _ (q2653 + q2114) _ (HeckeWeil.Money.payLeft _ _ _ q2066 _ q2671)
     let q2676 := q2653 + q2125
     have q2677 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1
       (q2095 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147790891882144584988425789381582056815853568
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304994343497117530750500176009792073871917056
       (Real.log 1))) + q2066 + q2676)
       (q2095 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147790891882144584988425789381582056815853568
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304994343497117530750500176009792073871917056
       (Real.log 1))) + q2066 + (q2653 + (q2113 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ _
       (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q2125 _ q2653 _ q2120))
     have q2678 := HeckeWeil.Money.payRight _ _ _
       (q2095 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147790891882144584988425789381582056815853568
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304994343497117530750500176009792073871917056
       (Real.log 1))) + q2066) _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q2114 q2653 _ (HeckeWeil.Money.payRight _ _ _ q2113 _ q2130))
     have q2680 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175134227577019042898773239140903959207675428864 13563314863101686215186648477622849140424704
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q2681 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304404634155243544393318147815112819561463808
       (Real.log 1)) _ q2680
     have q2682 := HeckeWeil.Money.payRight _ _ _ q2095 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2681)
     have q2683 := HeckeWeil.Money.payLeft _ _ _ q2676 _ (HeckeWeil.Money.payLeft _ _ _ q2140 _ q2682)
     have q2684 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 23
       (q2095 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175134227577019042898773239140903959207675428864
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304404634155243544393318147815112819561463808
       (Real.log 1))) + q2140 + q2676)
       (q2095 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147790891882144584988425789381582056815853568
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304404634155243544393318147815112819561463808
       (Real.log 1))) + q2140 + q2676) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q2683
     have q2685 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304404634155243544393318147815112819561463808 589709341873986357182028194679254310453248
       (Real.log 1)
     have q2686 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147790891882144584988425789381582056815853568
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q2685
     have q2687 := HeckeWeil.Money.payRight _ _ _ q2095 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2686)
     have q2688 := HeckeWeil.Money.payLeft _ _ _ q2676 _ (HeckeWeil.Money.payLeft _ _ _ q2140 _ q2687)
     have q2690 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2
       (q2095 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175134227577019042898773239140903959207675428864
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304404634155243544393318147815112819561463808
       (Real.log 1))) + q2140 + (q2653 + (q2124 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))))
       (q2095 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175134227577019042898773239140903959207675428864
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304404634155243544393318147815112819561463808
       (Real.log 1))) + q2140 + (q2653 + (q2124 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log
       (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0))
       (@HeckeWeil.Money.payRight 1179418683747972714364056389358508620906496 _ _ _ _ (@HeckeWeil.Money.payRight 1179418683747972714364056389358508620906496 _ _ q2653 _ (HeckeWeil.Money.payRight _ _ _ q2124 _ q2151)))
     have q2691 := HeckeWeil.Money.payRight _ _ _
       (q2095 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175134227577019042898773239140903959207675428864
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304404634155243544393318147815112819561463808
       (Real.log 1))) + q2140) _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q2653 _ (HeckeWeil.Money.payRight _ _ _ q2124 _ q2156))
     have q2693 := HeckeWeil.Money.payScale 1179418683747972714364056389358508620906496 1
       (q2095 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175134227577019042898773239140903959207675428864
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304404634155243544393318147815112819561463808
       (Real.log 1))) + q2140 + (q2653 + (q2113 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 12383896179353713500822592088264340519518208 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)))))))
       (q2095 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175134227577019042898773239140903959207675428864
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304404634155243544393318147815112819561463808
       (Real.log 1))) + q2140 + (q2653 + (q2113 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 12383896179353713500822592088264340519518208
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) (@HeckeWeil.Money.payRight 1179418683747972714364056389358508620906496 _ _ _ _
       (@HeckeWeil.Money.payRight 1179418683747972714364056389358508620906496 _ _ q2653 _ (HeckeWeil.Money.payRight _ _ _ q2113 _ q2162)))
     have q2694 := HeckeWeil.Money.payRight _ _ _
       (q2095 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175134227577019042898773239140903959207675428864
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525304404634155243544393318147815112819561463808
       (Real.log 1))) + q2140) _ (@HeckeWeil.Money.payRight 1179418683747972714364056389358508620906496 _ _ q2653 _ (HeckeWeil.Money.payRight _ _ _ q2113 _ q2167))
     have q2697 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525302635506129621585321772063231075056630104064 1769128025621959071546084584037762931359744
       (Real.log 1)
     have q2698 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175134227577019042898773239140903959207675428864
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q2697
     have q2699 := HeckeWeil.Money.payRight _ _ _ q2095 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2698)
     have q2700 := HeckeWeil.Money.payLeft _ _ _ (q2653 + q2180) _ (HeckeWeil.Money.payLeft _ _ _ q2140 _ q2699)
     have q2701 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1769128025621959071546084584037762931359744 7 _ _ _ (@HeckeWeil.Money.payRight 12383896179353713500822592088264340519518208 _ _ _ _
       (@HeckeWeil.Money.payRight 12383896179353713500822592088264340519518208 _ q2180 q2653 _ (HeckeWeil.Money.payRight _ _ _ q2113 _ q2176)))) q2700
     have q2703 := HeckeWeil.Money.payLeaf 0 294854670936993178591014097339627155226624 q2021
     have q2704 := HeckeWeil.Money.payLeft _ _ _ q2632 _ (HeckeWeil.Money.payRight _ _ _ q2019 _ q2703)
     have q2705 := HeckeWeil.Money.payLeft _ _ _ q2193 _ (HeckeWeil.Money.payRight _ _ _ q2076 _ q2704)
     let q2706 := q2095 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175134227577019042898773239140903959207675428864
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525302635506129621585321772063231075056630104064
       (Real.log 1)))
     let q2707 := q2706 + q2140
     let q2708 := q2196 + q2632
     have q2709 := HeckeWeil.Money.payLeft _ _ _ q2708 _ (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 _ q2200 q2017 q319 (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 q451 q2010 q2075 q319
       (@HeckeWeil.Money.payLeaf 0 294854670936993178591014097339627155226624 q319)))
     have q2710 := HeckeWeil.Money.payRight _ _ _ q2707 _ (HeckeWeil.Money.payLeft _ _ _ q2193 _ q2709)
     have q2711 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q2710 (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 _ _ q2707 q2014 (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 _ _ q2193 q2014
       (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 q2343 _ q2708 q2014 (HeckeWeil.Money.payRight _ _ _ q2200 _ q2202))))
     have q2713 := HeckeWeil.Money.payLeaf 294854670936993178591014097339627155226624 294854670936993178591014097339627155226624 q324
     have q2714 := HeckeWeil.Money.payLeft _ _ _ q2632 _ (HeckeWeil.Money.payLeft _ _ _ q2195 _ q2713)
     have q2715 := HeckeWeil.Money.payLeft _ _ _ q2193 _ (HeckeWeil.Money.payRight _ _ _ q2227 _ q2714)
     have q2716 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 _ _ q2707 q2016 (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 _ _ q2193 q2016
       (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 q2343 q2227 q2708 q2016 q2339))) (HeckeWeil.Money.payRight _ _ _ q2707 _ q2715)
     have q2718 := HeckeWeil.Money.payRight _ _ _ q2227 _
       (@HeckeWeil.Money.payRight 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 _ q2632 q2240 _
       (@HeckeWeil.Money.payLeft 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 _ _ q2024 _
       (@HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261022608896768569887744608548268264704841883442587925275457078446117974147739193839307607337526927689792144082264948521285515967121714819745051413521263677304009446882333254658262242621569507645788197256056512051024482005675381859016529218000830578478158075478553535640988469017436471199566869812389518406963827496575054519956221780138251460954815550506669602258102250767384576 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 _)))
     have q2719 := HeckeWeil.Money.payRight _ _ _ q2707 _ (HeckeWeil.Money.payLeft _ _ _ q2244 _ q2718)
     have q2720 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q2719
       (@HeckeWeil.Money.payRight 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 _ _ q2707 q371
       (@HeckeWeil.Money.payRight 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 q2244 q2193 _ q371 q2248))
     have q2721 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261022608896768569887744608548268264704841883442587925275457078446117974147739193839307607337526927689792144082264948521285515967121714819745051413521263677304009446882333254658262242621569507645788197256056512051024482005675381859016529218000830578478158075478553535640988469017436471199566869812389518406963827496575054519956221780138251460954815550506669602258102250767384576
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q2251
     have q2722 := HeckeWeil.Money.payRight _ _ _ q2227 _ (HeckeWeil.Money.payRight _ _ _ q2240 _ q2721)
     have q2723 := HeckeWeil.Money.payRight _ _ _ q2707 _ (HeckeWeil.Money.payLeft _ _ _ q2244 _ q2722)
     let q2727 := q2227 + (q2240 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261022608896768569887744608548268264704841883442587925275457078446117974147739193839307607337526927689792144082264948521285515967121714819745051413521263677304009446882333254658262242621569507645788197256056512051024482005675381859016529218000830578478158075478553535640988469017436471199566869812389518406963827496575054519956221780138251460954815550506669602258102250767384576
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q2260)) + q2244
     have q2728 := HeckeWeil.Money.payLeft _ _ _ q2727 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q2706 q295 (HeckeWeil.Money.payLeft _ _ _ q2139 _ q2258))
     have q2729 := HeckeWeil.Money.payLeft _ _ _ q2727 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q2140 q2706 q329 q2264)
     have q2730 := HeckeWeil.Money.payLeft _ _ _ q2727 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q2706 q1580 (HeckeWeil.Money.payLeft _ _ _ q2139 _ q2269))
     have q2733 := HeckeWeil.Money.payLeaf 31785851826234121085433061710179787146788864 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175102441725192808777687806079193779420528640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q2734 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525302635506129621585321772063231075056630104064
       (Real.log 1)) _ q2733
     have q2735 := HeckeWeil.Money.payRight _ _ _ q2095 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2734)
     have q2736 := HeckeWeil.Money.payLeft _ _ _ q2727 _ (HeckeWeil.Money.payLeft _ _ _ q2295 _ q2735)
     let q2737 := q2050 + (HeckeWeil.Money.scale 31785851826234121085433061710179787146788864 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525302635506129621585321772063231075056630104064
       (Real.log 1))
     let q2738 := q2095 + q2737 + q2295 + q2727
     have q2739 := HeckeWeil.Money.payScale 3823270468299883225627382253976756305840085744253035252256807678460245724036751985748316733900426373915726260968591604963246118636936283043956645203441324310800589433254203902722774135882646519764097883022588685031152954884050500669113741831625125392768795963371470752472728051648496305558364918660621193762720948809030585892292776746574776490582445704967938918351731590957814689094020046105194651456822549599383172655910256617510244172519280877768780607919377942052864 10000 q2738
       (q2706 + q2295 + q2727) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q2736
     have q2740 := HeckeWeil.Money.payLeaf 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 1
     have q2741 := HeckeWeil.Money.payLeft _ _ _ q2737 _ (HeckeWeil.Money.payLeft _ _ _ q2089 _ q2740)
     have q2742 := HeckeWeil.Money.payLeft _ _ _ q2727 _ (HeckeWeil.Money.payLeft _ _ _ q2295 _ q2741)
     let q2743 := q2301 + q2737 + q2295 + q2727
     have q2744 := HeckeWeil.Money.payScale 3823270468299883225627382253976756305840085744253035252256807678460245724036751985748316733900426373915726260968591604963246118636936283043956645203441324310800589433254203902722774135882646519764097883022588685031152954884050500669113741831625125392768795963371470752472728051648496305558364918660621193762720948809030585892292776746574776490582445704967938918351731590957814689094020046105194651456822549599383172655910256617510244172519280877768780607919377942052864 6932 q2738 q2743 1 q2742
     have q2746 := HeckeWeil.Money.payLeaf 294854670936993178591014097339627155226624 31490997155297127906842047612840159991562240 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q2747 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525302635506129621585321772063231075056630104064
       (Real.log 1)) _ q2746
     have q2748 := HeckeWeil.Money.payRight _ _ _ q2301 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2747)
     have q2749 := HeckeWeil.Money.payLeft _ _ _ q2727 _ (HeckeWeil.Money.payLeft _ _ _ q2295 _ q2748)
     let q2750 := q2301 + (q2050 + (HeckeWeil.Money.scale 294854670936993178591014097339627155226624 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525302635506129621585321772063231075056630104064
       (Real.log 1)))
     have q2751 := HeckeWeil.Money.payScale 3311356167749435111129552850982140903424 9510 (q2750 + q2295 + q2727) q2743 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q2749
     have q2754 := HeckeWeil.Money.payLeft _ _ _
       (q2227 + (q2240 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261022608896768569887744608548268264704841883442587925275457078446117974147739193839307607337526927689792144082264948521285515967121714819745051413521263677304009446882333254658262242621569507645788197256056512051024482005675381859016529218000830578478158075478553535640988469017436471199566869812389518406963827496575054519956221780138251460954815550506669602258102250767384576
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q2260)) + (q2243 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744
       (Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))) _
       (@HeckeWeil.Money.payRight 147427335468496589295507048669813577613312 _ q2295 q2750 q40 (@HeckeWeil.Money.payRight 147427335468496589295507048669813577613312 _ q2065 q2294 q40
       (@HeckeWeil.Money.payLeft 147427335468496589295507048669813577613312 q2003 q2056 q2064 q40 q2047)))
     have q2756 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248
       (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log
       (HeckeWeil.Money.NormLemma.qp 11920928955078124 0))) _ (HeckeWeil.Money.payLeft _ _ _ q529 _ q2246)
     have q2757 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (HeckeWeil.Money.NormLemma.qp 390624 0)) + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)) + (HeckeWeil.Money.scale 1769128025621959071546084584037762931359744 (Real.log
       (HeckeWeil.Money.NormLemma.qp 78124 0)) + HeckeWeil.Money.scale 13563314863101686215186648477622849140424704 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q2756
     have q2758 := HeckeWeil.Money.payRight _ _ _
       (q2227 + (q2240 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261022608896768569887744608548268264704841883442587925275457078446117974147739193839307607337526927689792144082264948521285515967121714819745051413521263677304009446882333254658262242621569507645788197256056512051024482005675381859016529218000830578478158075478553535640988469017436471199566869812389518406963827496575054519956221780138251460954815550506669602258102250767384576
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q2260))) _ q2757
     have q2759 := HeckeWeil.Money.payRight _ _ _ (q2750 + (q2294 + (q2003 + (q2004 + q2063)))) _ q2758
     have q2761 := HeckeWeil.Money.payRight _ _ _ q2750 _ (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 q2007 _ q2294 q2005 (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 _ _ q2003 q2005
       (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 q2006 q2063 q2004 q2005 q2059)))
     have q2762 := HeckeWeil.Money.payLeft _ _ _
       (q2227 + (q2240 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261022608896768569887744608548268264704841883442587925275457078446117974147739193839307607337526927689792144082264948521285515967121714819745051413521263677304009446882333254658262242621569507645788197256056512051024482005675381859016529218000830578478158075478553535640988469017436471199566869812389518406963827496575054519956221780138251460954815550506669602258102250767384576
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q2260)) + q2087) _ q2761
     have q2763 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261022608896768569887744608548268264704841883442587925275457078446117974147739193839307607337526927689792144082264948521285515967121714819745051413521263677304009446882333254658262242621569507645788197256056512051024482005675381859016529218000830578478158075478553535640988469017436471199566869812389518406963827496575054519956221780138251460954815550506669602258102250767384576
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q2260) _ (HeckeWeil.Money.payRight _ _ _ q2239 _ q2703)
     have q2764 := HeckeWeil.Money.payLeft _ _ _ q2087 _ (HeckeWeil.Money.payRight _ _ _ q2227 _ q2763)
     let q2765 := q2750 + q2335
     have q2767 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261022608896768569887744608548268264704841883442587925275457078446117974147739193839307607337526927689792144082264948521285515967121714819745051413521263677304009446882333254658262242621569507645788197256056512051024482005675381859016529218000830578478158075478553535640988469017436471199566869812389518406963827496575054519956221780138251460954815550506669602258102250767384576
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q2260) _ (HeckeWeil.Money.payLeft _ _ _ q2022 _ q2713)
     have q2768 := HeckeWeil.Money.payLeft _ _ _ q2087 _ (HeckeWeil.Money.payRight _ _ _ q2227 _ q2767)
     have q2771 := HeckeWeil.Money.payLeaf 0 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261022608896768569887744608548268264704841883442587925275457078446117974147739193839307607337526927689792144082264948521285515967121714819745051413521263677304009446882333254658262242621569507645788197256056512051024482005675381859016529218000830578478158075478553535640988469017436471199566869812389518406963827496575054519956221780138251460954815550506669602258102250767384576
       (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q2772 := HeckeWeil.Money.payRight _ _ _ q2023 _ (HeckeWeil.Money.payLeft _ _ _ q2260 _ q2771)
     have q2773 := HeckeWeil.Money.payLeft _ _ _ q2087 _ (HeckeWeil.Money.payRight _ _ _ q2227 _ q2772)
     have q2774 := HeckeWeil.Money.payRight _ _ _ (q2750 + q2386) _ q2773
     have q2775 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261027909478945820845848618351025178079784300137463757683530807284283391432410998392260648803846807240916410786935430280876236031264901730713621885526590487548661057002981789819372522180327348714935243088934864100929233237060026692311965780435458743019321585672116141783186181096579320799060789014808166204351655142423360221496019525302635506129621585321772063231075056630104064 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261022608896768569887744608548268264704841883442587925275457078446117974147739193839307607337526927689792144082264948521285515967121714819745051413521263677304009446882333254658262242621569507645788197256056512051024482005675381859016529218000830578478158075478553535640988469017436471199566869812389518406963827496575054519956221780138251460954815550506669602258102250767384576
       (Real.log 1)
     have q2776 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 294854670936993178591014097339627155226624 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q2775
     have q2777 := HeckeWeil.Money.payRight _ _ _ q2301 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2776)
     have q2778 := HeckeWeil.Money.payLeft _ _ _ (q2227 + q2413 + q2087) _ (HeckeWeil.Money.payLeft _ _ _ q2386 _ q2777)
     have q2780 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q2251
     have q2781 := HeckeWeil.Money.payRight _ _ _ q2227 _ (HeckeWeil.Money.payRight _ _ _ q2023 _ q2780)
     let q2782 := q2301 + (q2050 + (HeckeWeil.Money.scale 294854670936993178591014097339627155226624 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 76465409365997664512547645079535126116801714885060705045136153569204914480735039714966334678008522050518375714390733593226899293442784626183580051682958987885730401365580150192231568256141373734930708554869200378802161751998386616550458673299047854164852670503885315044477634764801896856360723440344991376151953715242735408551328494998436289321497479661150669677424174650114015791998627658827197684611315482638998414741452241305440886967084437135828441665489177307397488640
       (Real.log 1)))
     have q2783 := HeckeWeil.Money.payRight _ _ _ (q2782 + q2386) _ (HeckeWeil.Money.payLeft _ _ _ q2087 _ q2781)
     have q2784 := HeckeWeil.Money.payLeft _ _ _ q2385 _
       (@HeckeWeil.Money.payLeft 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 _ _ q1998 q295
       (@HeckeWeil.Money.payLeaf 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872580422894561781058336005145902448640000000000 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 q295))
     have q2785 := HeckeWeil.Money.payRight _ _ _ q2782 _ (HeckeWeil.Money.payLeft _ _ _ q2007 _ q2784)
     have q2786 := HeckeWeil.Money.payLeft _ _ _ (q2227 + q2421 + q2087) _ q2785
     let q2788 := q2427 + q2385 + q2007
     have q2789 := HeckeWeil.Money.payRight _ _ _ (q2782 + q2788) _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q2087 q320 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q2227 q2421 q320
       (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q2012 q2200 q2226 q320 (HeckeWeil.Money.payRight _ _ _ q2010 _ q2424))))
     have q2791 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721622902225966540628584889133947162319650816 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652719264064858470595199856776355230145077837824
       (Real.log 1)
     have q2792 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 294854670936993178591014097339627155226624 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q2791
     have q2793 := HeckeWeil.Money.payRight _ _ _ q2301 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2792)
     let q2794 := q2012 + q2226
     let q2795 := q2794 + q2421 + q2028
     have q2796 := HeckeWeil.Money.payLeft _ _ _ q2795 _ (HeckeWeil.Money.payLeft _ _ _ q2788 _ q2793)
     have q2797 := HeckeWeil.Money.payLeaf 294854670936993178591014097339627155226624 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652719264064858470595199856776355230145077837824
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q2798 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721622902225966540628584889133947162319650816
       (Real.log 1)) _ q2797
     have q2799 := HeckeWeil.Money.payRight _ _ _ q2301 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2798)
     have q2800 := HeckeWeil.Money.payLeft _ _ _ q2795 _ (HeckeWeil.Money.payLeft _ _ _ q2788 _ q2799)
     let q2801 := q2301 + (q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652719558919529407588378447790452569772233064448
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721622902225966540628584889133947162319650816
       (Real.log 1))) + q2788
     have q2802 := HeckeWeil.Money.payScale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652719264064858470595199856776355230145077837824 1
       (q2301 + (q2050 + (HeckeWeil.Money.scale 294854670936993178591014097339627155226624 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721622902225966540628584889133947162319650816
       (Real.log 1))) + q2788 + q2795) (q2801 + q2795) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q2800
     have q2803 := HeckeWeil.Money.payRight _ _ _ q2794 _
       (@HeckeWeil.Money.payRight 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652719264064858470595199856776355230145077837824 _ q2632 q2023 _
       (@HeckeWeil.Money.payLeft 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652719264064858470595199856776355230145077837824 _ _ q2024 _
       (@HeckeWeil.Money.payLeaf 0 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652719264064858470595199856776355230145077837824 _)))
     have q2804 := HeckeWeil.Money.payRight _ _ _ q2801 _ (HeckeWeil.Money.payLeft _ _ _ q2028 _ q2803)
     have q2807 := HeckeWeil.Money.payLeft _ _ _ q2007 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q2385 q2427 q1569 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q2001 q2293 q2384 q1569
       (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q1569)))
     let q2808 := HeckeWeil.Money.scale 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755626634105529659756057610123472847929785269054902466459296986888768659960477355950746830671665614780288658464920005515747643288309664093780743612828032627795619423151359523721505993806755310665159139071865291188133992759892343822021246688473664714988095381934533885085302244559142849599493919202418647797387827645848305701539797745161435498465436103029192319999576534310453248 1 + q2089
     let q2809 := q2050 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652795041715289277842097747399371514323971080192
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721622902225966540628584889133947162319650816
       (Real.log 1))
     let q2810 := q2808 + q2809
     let q2811 := q2794 + q2633 + q2028
     have q2812 := HeckeWeil.Money.payLeft _ _ _ q2811 _ (HeckeWeil.Money.payRight _ _ _ q2810 _ q2807)
     have q2813 := HeckeWeil.Money.payLeaf 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755626634105529659756057610123472847929785269054902466459296986888768659960477355950746830671665614780288658464920005515747643288309664093780743612828032627795619423151359523721505993806755310665159139071865291188133992759892343822021246688473664714988095381934533885085302244559142849599493919202418647797387827645848305701539797745161435498465436103029192319999576534310453248 589709341873986357182028194679254310453248 1
     have q2814 := HeckeWeil.Money.payLeft _ _ _ q2809 _ (HeckeWeil.Money.payLeft _ _ _ q2089 _ q2813)
     have q2815 := HeckeWeil.Money.payLeft _ _ _ q2811 _ (HeckeWeil.Money.payLeft _ _ _ q2788 _ q2814)
     have q2816 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652719558919529407588378447790452569772233064448 75482795759870253719299608918944551738015744
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q2817 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721622902225966540628584889133947162319650816
       (Real.log 1)) _ q2816
     have q2818 := HeckeWeil.Money.payRight _ _ _ q2301 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2817)
     have q2819 := HeckeWeil.Money.payLeft _ _ _ q2811 _ (HeckeWeil.Money.payLeft _ _ _ q2788 _ q2818)
     let q2820 := q2801 + q2811
     have q2821 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q2820 (q2301 + q2809 + q2788 + q2811) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q2819
     have q2822 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2812 q2815) (HeckeWeil.Money.payNeg _ _ _ _ q2821)
     let q2823 := q2384 + q2001
     let q2824 := q2427 + q2823 + q2007
     have q2825 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q2810 + q2824 + q2811) q2820 q2600 q2822
     have q2826 := HeckeWeil.Money.payLeaf 147427335468496589295507048669813577611579 1733 q23
     have q2827 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q2826
     have q2828 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652795041715289277842097747399371514323971080192
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721622902225966540628584889133947162319650816
       (Real.log 1)) _ q2827
     have q2829 := HeckeWeil.Money.payLeft _ _ _ q2824 _ (HeckeWeil.Money.payRight _ _ _ q2808 _ q2828)
     have q2831 := HeckeWeil.Money.payLeft _ _ _ q2823 _
       (@HeckeWeil.Money.payLeft 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872580422894561781058336005145902448640000000000 _ _ q1998 q295
       (@HeckeWeil.Money.payLeaf 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872580422894561781058336005145902448640000000000 q295))
     let q2832 := q1993 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175148085746553081578167016803478921683971080192
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721622902225966540628584889133947162319650816
       (Real.log 1))
     let q2833 := q2090 + q2832
     have q2834 := HeckeWeil.Money.payRight _ _ _ q2833 _ (HeckeWeil.Money.payLeft _ _ _ q2007 _ q2831)
     have q2835 := HeckeWeil.Money.payLeaf 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872580422894561781058336005145902448640000000000 1
     have q2836 := HeckeWeil.Money.payLeft _ _ _ q2832 _ (HeckeWeil.Money.payLeft _ _ _ q2089 _ q2835)
     have q2837 := HeckeWeil.Money.payLeft _ _ _ q2811 _ (HeckeWeil.Money.payLeft _ _ _ q2824 _ q2836)
     have q2838 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q2811 _ q2834) q2837
     have q2839 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652795041715289277842097747399371514323971080192 2713898074752490549253019011539647970517347776426192933749165140693649751963931111957230755778330175624552791286660910448672841311698415908081666727326845261624381772050002488463134084014627403287466433716249551232630468938154647263519966529620245075717219104054344805228584521138994940886631638347672262567754674332519188376445522353044031263803736069269404107407360000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q2840 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721622902225966540628584889133947162319650816
       (Real.log 1)) _ q2839
     have q2841 := HeckeWeil.Money.payRight _ _ _ q2808 _ (HeckeWeil.Money.payRight _ _ _ q1993 _ q2840)
     have q2842 := HeckeWeil.Money.payLeft _ _ _ q2811 _ (HeckeWeil.Money.payLeft _ _ _ q2824 _ q2841)
     let q2843 := q2808 + (q1993 + (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652795041715289277842097747399371514323971080192
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721622902225966540628584889133947162319650816
       (Real.log 1))) + q2824 + q2811
     have q2844 := HeckeWeil.Money.payScale 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872580422894561781058336005145902448640000000000 1024 q2843
       (q2808 + q2832 + q2824 + q2811) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q2842
     have q2845 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q2838 (HeckeWeil.Money.payNeg _ _ _ _ q2844)
     let q2846 := q1999 + q2823 + q2007
     have q2847 := HeckeWeil.Money.payScale 14742733546837864742713225139837717197264314913790935040000000000 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216
       (q2833 + q2846 + q2811) q2843 q2468 q2845
     have q2848 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 1) _
       (@HeckeWeil.Money.payLeft 14742733546837864742713225139837717197264314913790935040000000000 _ _ q1839 q15
       (@HeckeWeil.Money.payLeaf 14742733546861453116388184594124998325051485086209064960000000000 14742733546837864742713225139837717197264314913790935040000000000 q15))
     have q2849 := HeckeWeil.Money.payLeft _ _ _ q2846 _ (HeckeWeil.Money.payLeft _ _ _ q2832 _ q2848)
     have q2851 := HeckeWeil.Money.payRight _ _ _
       (HeckeWeil.Money.scale 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 1) _
       (@HeckeWeil.Money.payLeft 14742733546849658929550704866981357761157900000000000000000000000 q1996 _ q1839 q15
       (@HeckeWeil.Money.payLeaf 14742733546849658929550704866981357761157900000000000000000000000 14742733546849658929550704866981357761157900000000000000000000000 q15))
     have q2852 := HeckeWeil.Money.payLeft _ _ _ q2846 _ (HeckeWeil.Money.payLeft _ _ _ q2832 _ q2851)
     have q2855 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175147790891882144584988425789381582056815853568 294854670936993178591014097339627155226624
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q2856 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721622902225966540628584889133947162319650816
       (Real.log 1)) _ q2855
     have q2857 := HeckeWeil.Money.payRight _ _ _ q2033 _ (HeckeWeil.Money.payRight _ _ _ q1993 _ q2856)
     have q2858 := HeckeWeil.Money.payLeft _ _ _ q2634 _ (HeckeWeil.Money.payLeft _ _ _ q2846 _ q2857)
     let q2859 := q2033 + q2832 + q2846
     have q2860 := HeckeWeil.Money.payScale 294854670936993178591014097339627155226624 1 (q2636 + q2846 + q2634) (q2859 + q2634) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q2858
     have q2861 := HeckeWeil.Money.payRight _ _ _ q2012 _ (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 _ _ q2015 q2016
       (@HeckeWeil.Money.payLeaf 294854670936993178591014097339627155226624 294854670936993178591014097339627155226624 q2016))
     have q2862 := HeckeWeil.Money.payLeft _ _ _ q2028 _ (HeckeWeil.Money.payLeft _ _ _ q2633 _ q2861)
     have q2863 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q2860 (HeckeWeil.Money.payRight _ _ _ q2859 _ q2862)
     have q2864 := HeckeWeil.Money.payLeft _ _ _ q2007 _ (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 q2823 _ q1999 q329 (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 q2384 q2000 q2001 q329
       (@HeckeWeil.Money.payLeaf 294854670936993178591014097339627155226624 294854670936993178591014097339627155226624 q329)))
     have q2865 := HeckeWeil.Money.payLeft _ _ _ q2634 _ (HeckeWeil.Money.payRight _ _ _ q2636 _ q2864)
     have q2871 := fun (q2596 : q2589 ≤ q329 → Real.log 1 ≤ q2016 → Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1 → q1580 = q2488 → Real.log 1 = 0 → q295 < q1580)
       (q2597 : HeckeWeil.Money.scale 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216 q2468 ≤ q15)
       (q2598 : Real.log 1 ≤ q2016) (q2599 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q2600 ≤ q23) (q2601 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) (q2602 : q320 ≤ q375) (q2603 : q370 ≤ q295) (q2604 : Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q2605 : q324 < q329) (q2606 : q1569 = Real.log
       (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0) + q1580) (q2607 : q1580 = q2488) (q2608 : 0 < q16) (q2609 : q370 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q371) (q2610 : q2014 = q2016 + q324)
       (q2611 : q2021 = q319 + q2014) (q2612 : q2005 ≤ q2021) (q2613 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q371)
       (q2614 : q40 < q42) (q2615 : HeckeWeil.Money.scale 9510 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q2616 : Real.log
       (HeckeWeil.Money.NormLemma.qp 78124 0) = HeckeWeil.Money.scale 7 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log 1) (q2617 : Real.log (HeckeWeil.Money.NormLemma.qp 390624 0) = HeckeWeil.Money.scale 1 (Real.log
       (HeckeWeil.Money.NormLemma.qp 78124 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (q2618 : Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 390624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 78124 0)) (q2619 : Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0) = HeckeWeil.Money.scale 23 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q2620 : Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 11920928955078124 0)) + Real.log
       (HeckeWeil.Money.NormLemma.qp 8388607 0)) (q2621 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q2622 : Real.log 1 = 0) (q2623 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q2624 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (q2625 : q375 = HeckeWeil.Money.scale 20000000000 q15) (q2626 : q319 = HeckeWeil.Money.scale 2 q320) (q2627 : q42 = HeckeWeil.Money.scale 2 q2005) (q2628 : q40 = q23) (q2629 : q1534 = q1535) =>
       have q2640 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2637 q2639 (HeckeWeil.Money.flipEq _ _ q2629) :); have q2643 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q2634 _ q2642)
       (@HeckeWeil.Money.payLeft 147427335468496589295507048669813577613312 _ _ q2634 q40 (@HeckeWeil.Money.payRight 147427335468496589295507048669813577613312 q2008 _ _ q40 (HeckeWeil.Money.payRight _ _ _ q2002 _ q2048)))
       (HeckeWeil.Money.flipEq _ _ q2628) :); have q2648 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q2634 _ q2645) q2647 (HeckeWeil.Money.weakenEq _ _ q2627) :);
       have q2655 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2650 q2654 (HeckeWeil.Money.weakenEq _ _ q2626) :); have q2656 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q2640 q2643)
       (HeckeWeil.Money.stepLL _ _ _ q2648 q2655) :); have q2660 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q2646 q375
       (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q2087 q2028 q2653 q375 q2082)) q2659 (HeckeWeil.Money.weakenEq _ _ q2625) :); have q2668 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2665 q2667
       (@HeckeWeil.Money.flipEq _ _ q2624) :); have q2673 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payZero 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872583371441271150990121915286875844911552266240 _) q2672
       (HeckeWeil.Money.flipEq _ _ q2622) :); have q2674 := (HeckeWeil.Money.stepLL _ _ _
       (@HeckeWeil.Money.payLe 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 _ q2664 _ _ _ q2666
       (@HeckeWeil.Money.payRight 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 q2657 _ _ _
       (@HeckeWeil.Money.payRight 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 q2087 q2114 q2653 _ q2107))
       (@HeckeWeil.Money.flipEq _ _ q2623)) q2673 :); have q2675 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q2660 q2668) q2674 :); have q2679 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2677 q2678) (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q2676 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q2066 q2140 _ _ q2133))
       (@HeckeWeil.Money.flipEq _ _ q2620) :); have q2689 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2684 q2688) (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q2676 _ _ _
       (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q2125 _ q2653 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q2124 _ q2130))) (@HeckeWeil.Money.flipEq _ _ q2619) :);
       have q2692 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2690 q2691) (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ _
       (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q2653 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q2124 q2113 _ _ (HeckeWeil.Money.payRight _ _ _ q2086 _ q2119))))
       (@HeckeWeil.Money.flipEq _ _ q2618) :); have q2695 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2693 q2694) (@HeckeWeil.Money.payRight 1179418683747972714364056389358508620906496 _ _ _ _
       (@HeckeWeil.Money.payRight 1179418683747972714364056389358508620906496 _ q2180 q2653 _ (HeckeWeil.Money.payRight _ _ _ q2113 _ q2170))) (@HeckeWeil.Money.flipEq _ _ q2617) :); have q2696 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ q2679 q2689) (HeckeWeil.Money.stepLL _ _ _ q2692 q2695) :); have q2702 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2701 (@HeckeWeil.Money.payRight 1769128025621959071546084584037762931359744 _ _ _ _
       (@HeckeWeil.Money.payRight 1769128025621959071546084584037762931359744 _ q2193 q2653 _ (HeckeWeil.Money.payRight _ _ _ q2113 _ q2189))) (@HeckeWeil.Money.flipEq _ _ q2616) :); have q2712 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ q2707 _ q2705) q2711 (@HeckeWeil.Money.weakenEq q2021 _ q2611) :); have q2717 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 _ _ q2707 q2014
       (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 _ _ q2193 q2014 (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 q2343 _ q2708 q2014 (HeckeWeil.Money.payRight _ _ _ q2200 _ q2202)))) q2716
       (HeckeWeil.Money.weakenEq _ _ q2610) :); have q2724 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2720 q2723 (@HeckeWeil.Money.flipEq q370 _ q2609) :); have q2725 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q2702 q2712)
       (HeckeWeil.Money.stepLL _ _ _ q2717 q2724) :); have q2726 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q2656 q2675) (HeckeWeil.Money.stepLL _ _ _ q2696 q2725) :); have q2731 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2728 q2729) q2730 (HeckeWeil.Money.flipEq _ _ q2607) :); have q2732 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payPlus 589709341873986357182028194679254310453248 _ _ _ _ q1580
       (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q2727 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q2706 _ q2284)) q2730)
       (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q2727 q1569 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q2295 q2706 q1569 q2287)) (@HeckeWeil.Money.flipEq q1569 _ q2606) :);
       have q2745 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q2739 q2744 q2621 :); have q2752 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2751 (@HeckeWeil.Money.payScale 3311356167749435111129552850982140903424 4096 _ _ _
       (@HeckeWeil.Money.payRight 13563314863101686215186648477622849140424704 q2727 _ _ _ (@HeckeWeil.Money.payRight 13563314863101686215186648477622849140424704 q2244 _ _ _ (HeckeWeil.Money.payRight _ _ _ q2243 _ q2315)))) q2615 :);
       have q2753 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q2731 q2732) (HeckeWeil.Money.stepTL _ _ _ q2745 q2752) :); have q2755 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q2754
       (@HeckeWeil.Money.payLeft 147427335468496589295507048669813577613312 _ _ _ q42 (@HeckeWeil.Money.payRight 147427335468496589295507048669813577613312 _ _ q2750 q42 q2322)) q2614 :); have q2760 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 _ _ _ _
       (@HeckeWeil.Money.payRight 2650291088625479052004901378456687471208347437916204036864419082708642335902276476520733159939775562133352335240879795360032071593455484285236002663405122325805060324267580555139779378920534573522916439176024952375615692322416647718281217314082270581755096781303071098856039571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 _ _ _ _ q2328)) q2759 q2613 :);
       have q2766 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2762 (HeckeWeil.Money.payRight _ _ _ q2765 _ q2764) q2612 :); have q2769 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q2765 _ q2768)
       (@HeckeWeil.Money.payLeft 294854670936993178591014097339627155226624 q2765 _ _ q329 (@HeckeWeil.Money.payRight 294854670936993178591014097339627155226624 q2335 q2386 q2750 q329 q2342)) q2605 :);
       have q2770 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q2755 q2760) (HeckeWeil.Money.stepLT _ _ _ q2766 q2769) :); have q2779 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q2774 q2778 q2604 :);
       have q2787 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2783 q2786 q2603 :); have q2790 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2789 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ q375
       (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q2087 q2028 _ q375 q2082)) q2602 :); have q2805 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q2796 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2802 q2804) q2601 :);
       have q2806 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q2779 q2787) (HeckeWeil.Money.stepLT _ _ _ q2790 q2805) :); have q2830 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2825
       (HeckeWeil.Money.payLeft _ _ _ q2811 _ q2829) q2599 :); have q2850 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2847 (HeckeWeil.Money.payLeft _ _ _ q2811 _ q2849) q2597 :); have q2870 := (fun (q2630 : q2589 ≤ q329) =>
       have q2853 := (HeckeWeil.Money.protectCut _ q2483 (q2596 q2630 q2598 q2601 q2604 q2607 q2622) q2608 :); have q2854 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q2811 _ q2852)
       (@HeckeWeil.Money.payLeft 14742733546849658929550704866981357761157900000000000000000000000 _ _ q2811 q16 (@HeckeWeil.Money.payLeft 14742733546849658929550704866981357761157900000000000000000000000 _ _ q2846 q16
       (@HeckeWeil.Money.payLeft 14742733546849658929550704866981357761157900000000000000000000000 q2030 q2033 q2832 q16 q1997))) q2853 :); have q2866 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2863 q2865 q2630 :);
       have q2867 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q2830 q2850) (HeckeWeil.Money.stepTL _ _ _ q2854 q2866) :); have q2868 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q2753 q2770)
       (HeckeWeil.Money.stepTT _ _ _ q2806 q2867) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q2726 q2868) :) :); (HeckeWeil.Money.refuteLe _ _ q2870 :)
     have q2879 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q295) _ (HeckeWeil.Money.payLeaf 2 1 (Real.log 1))
     have q2880 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q2879
     have q2882 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 1 q295)
     have q2883 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q2882
     have q2884 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 3 (Real.log 1) + HeckeWeil.Money.scale 1 q295)) _ (@HeckeWeil.Money.payLeft 1 _ _ q2492 q329
       (@HeckeWeil.Money.payRight 1 q779 _ q2491 q329 (HeckeWeil.Money.payLeaf 0 1 q329)))
     have q2885 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q2497 _ q2883) q2884
     let q2887 := HeckeWeil.Money.scale 3 (Real.log 1) + q2502
     let q2888 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q2887
     have q2889 := HeckeWeil.Money.payRight _ _ _ q2888 _ (@HeckeWeil.Money.payRight 1 _ q2492 q2509 _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _)))
     let q2890 := q2509 + (HeckeWeil.Money.scale 1 q2016 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
     have q2891 := HeckeWeil.Money.payLeft _ _ _ q2502 _ (HeckeWeil.Money.payLeaf 3 1 (Real.log 1))
     have q2892 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q2891
     let q2895 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q2887
     have q2896 := HeckeWeil.Money.payScale 1 1 (q2888 + q2890) (q2895 + q2890) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 1 q2888 _ q2890 _ (@HeckeWeil.Money.payLeft 1 _ _ q2887 _
       (@HeckeWeil.Money.payLeaf 1 1 _)))
     have q2897 := HeckeWeil.Money.payRight _ _ _ q2895 _ (@HeckeWeil.Money.payRight 1 _ q2492 q2509 _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _)))
     let q2899 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q2503
     have q2900 := HeckeWeil.Money.payRight _ _ _ q2899 _ (@HeckeWeil.Money.payRight 1 q2492 _ q2509 q2016 (@HeckeWeil.Money.payLeft 1 _ _ _ q2016 (@HeckeWeil.Money.payLeaf 1 1 q2016)))
     let q2902 := q2509 + q2492
     have q2903 := HeckeWeil.Money.payScale 1 1 (q2504 + q2902) (q2899 + q2902) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 1 q2504 q2899 _ _ (@HeckeWeil.Money.payLeft 1 _ _ q2503 _
       (@HeckeWeil.Money.payLeaf 1 1 _)))
     have q2909 := fun (q2872 : q2589 ≤ q329) (q2873 : Real.log 1 ≤ q2016) (q2874 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
       (q2875 : Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q2876 : q1580 = q2488) (q2877 : Real.log 1 = 0) => have q2881 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _)
       (HeckeWeil.Money.payLeft _ _ _ q2493 _ q2880) (HeckeWeil.Money.flipEq _ _ q2877) :); have q2886 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2885 (@HeckeWeil.Money.payRight 1 q2497 _ _ q1580 (@HeckeWeil.Money.payLeft 1 _ q2509 q2492 q1580
       (@HeckeWeil.Money.payLeft 1 q2491 q2508 q779 q1580 (HeckeWeil.Money.payLeaf 1 1 q1580)))) (HeckeWeil.Money.flipEq _ _ q2876) :); have q2893 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q2889
       (HeckeWeil.Money.payLeft _ _ _ q2890 _ q2892) q2875 :); have q2894 := (HeckeWeil.Money.stepLT _ _ _ q2881 (HeckeWeil.Money.stepLT _ _ _ q2886 q2893) :); have q2898 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ q2890 _ q2892) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2896 q2897) q2874 :); have q2901 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q2895 _ _
       (@HeckeWeil.Money.payRight 1 q2503 q2887 _ _ (@HeckeWeil.Money.payLeft 1 _ _ q2502 _ (HeckeWeil.Money.payLeaf 2 1 (Real.log 1))))) q2900 q2873 :); have q2904 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2903 q2900) (@HeckeWeil.Money.payRight 1 q2902 _ q2504 q329 (@HeckeWeil.Money.payLeft 1 q2509 _ q2492 q329 q2511)) q2872 :); have q2908 := (fun (q2878 : q1580 ≤ q295) =>
       have q2905 := (HeckeWeil.Money.stepLL _ _ _ q2904 (@HeckeWeil.Money.payLe 1 _ _ _ q1580 q295 (@HeckeWeil.Money.payRight 1 q2493 _ q2504 q1580 (HeckeWeil.Money.payLeft _ _ _ q2492 _ q2525))
       (@HeckeWeil.Money.payLeft 1 q2504 _ q2493 q295 q2499) q2878) :); have q2906 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q2898 q2901) q2905 :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepTT _ _ _ q2894 q2906) :) :); (HeckeWeil.Money.refuteLe _ _ q2908 :)
     have q2911 := HeckeWeil.Money.DB.Same.pos q1769 (HeckeWeil.Money.DB.mulPP _ _ q2280 q787)
     have q2912 := HeckeWeil.Money.LogConst.splitLog 78124 4 7 0 rfl
     have q2913 := HeckeWeil.Money.LogConst.splitLog 390624 78124 1 4 rfl
     have q2914 := HeckeWeil.Money.LogConst.splitLog 11920928955078124 390624 2 78124 rfl
     have q2915 := HeckeWeil.Money.LogConst.splitLog 99999999999999999999999 11920928955078124 1 8388607 rfl
     have q2916 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have q2925 := HeckeWeil.Money.payLeft _ _ _ q2007 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q2407 q1999 q1569 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q2001 q2293 q2000 q1569
       (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q1569)))
     let q2926 := q2033 + q2051
     have q2927 := HeckeWeil.Money.payLeft _ _ _ q2029 _ (HeckeWeil.Money.payRight _ _ _ q2926 _ q2925)
     have q2928 := HeckeWeil.Money.payLeft _ _ _ q2467 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q2033 _ q2051 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q2032 _
       (@HeckeWeil.Money.payLeaf 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581012603903655044693187174097127894310453248 589709341873986357182028194679254310453248 _)))
     have q2929 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q2927 (HeckeWeil.Money.payLeft _ _ _ q2029 _ q2928)
     let q2930 := HeckeWeil.Money.scale 26502910886254790520049013784566874712083474379162040368644190827086423359022764765207331599397755623983814441034277005605222094391242314060707464550255260122469685951318141453674270309938505675004726525112584764635952283256238070638296458376825369222673293618091035256140950854027376390130585616155426115163181617144200021405373528407256350632717513626837752582014203388519571424799746959601209323898693913822924152850769898872581602313245529031050369202291807148620906496 1 + q2032
     have q2931 := HeckeWeil.Money.payLeaf 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004263739157262609685916049632461186369362830439566452034413243108005894332542039027227741358826465197640978830225886850311529548840505006691137418316251253927687959633714707524727280516484963055583649186606211937627209488090305858922927767465747764905824457049679389183517315909578146890940200461051946514568225495993831726559102566175072013241451337338090535166365297877922611200 75482795759870253719299608918944551738015744
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q2932 := HeckeWeil.Money.payLeft _ _ _
       (HeckeWeil.Money.scale 38232704682998832256273822539767563058400857442530352522568076784602457240367519857483167339004261025259187857195366796613449646721392313091790025841479493942865200682790075096115784128070686867465354277434600189401080875999193308275229336649523927082426335251942657522238817382400948428180361720172495688075976857621367704275664247499218144660748739830575334838712087325057007895999313829413598842305657741319499207370726120652721328047555029547449993875036607535164424192
       (Real.log 1)) _ q2931
     have q2933 := HeckeWeil.Money.payRight _ _ _ q2930 _ (HeckeWeil.Money.payRight _ _ _ q2050 _ q2932)
     have q2934 := HeckeWeil.Money.payLeft _ _ _ q2029 _ (HeckeWeil.Money.payLeft _ _ _ q2467 _ q2933)
     let q2935 := q2930 + q2455 + q2467 + q2029
     have q2936 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q2935 (q2930 + q2051 + q2467 + q2029) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q2934
     have q2937 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q2929 (HeckeWeil.Money.payNeg _ _ _ _ q2936)
     have q2938 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q2926 + q2008 + q2029) q2935 q2600 q2937
     have q2939 := HeckeWeil.Money.payLeft _ _ _ q2029 _ (@HeckeWeil.Money.payLeft 1733 q2926 _ q2008 q23 (@HeckeWeil.Money.payRight 1733 q2051 q1994 q2033 q23 (@HeckeWeil.Money.payLeft 1733 q2050 q1993 _ q23 q2827)))
     have q2940 := HeckeWeil.Money.payLe _ _ _ _ _ _ q2938 q2939 (@HeckeWeil.Money.Bridge.tangent _ q23 q1569 (@HeckeWeil.Money.Bridge.right q23) 128 q2911)
     have q2944 := fun (q1992 : ¬q6 ≤ q3) => have q2211 := (HeckeWeil.Money.refuteLe _ _ (@HeckeWeil.Money.Translate.no _ _ q1991 q1992) :); have q2212 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.relax _ _
       (Real.exp_pos q23)) q2211 :); have q2220 := (HeckeWeil.Money.protectCut _ q2210 q2212 (HeckeWeil.Money.stepLL _ _ _ q2213 q2219) :); have q2222 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepTL _ _ _ q2220 q2221) :);
       have q2223 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2194 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2199 q2204) (HeckeWeil.Money.weakenEq _ _ q2222) :); have q2236 := (HeckeWeil.Money.protectCut _ q2235
       (HeckeWeil.Money.stepTL _ _ _ q2220 q2221) (HeckeWeil.Money.DB.evenNN (Nat.cast d) 1) :); have q2237 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q2236) :); have q2238 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2204
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q2225 q2229) q2237 :); have q2256 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q2191 q2223) (HeckeWeil.Money.stepLL _ _ _ q2238 q2255) :);
       have q2257 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q2080 q2117) (HeckeWeil.Money.stepLL _ _ _ q2173 q2256) :); have q2324 := (HeckeWeil.Money.DB.logPosLt _ _ (Real.exp_pos q23) q2211 :);
       have q2325 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q2321 q2323 q2324 :); have q2338 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2333 q2337 (HeckeWeil.Money.DB.logPosLe _ _ q2220 q2221) :); have q2380 := (HeckeWeil.Money.Bridge.cmpLt _ _ _
       (HeckeWeil.Money.Bridge.right (Nat.cast k)) _ _ _ (HeckeWeil.Money.Bridge.right q2) (HeckeWeil.Money.protectCut _ q2350 q2236 q812) q2379 :); have q2381 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ q2336 _ q2341) q2344 q2380 :); have q2382 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q2325 q2331) (HeckeWeil.Money.stepLT _ _ _ q2338 q2381) :);
       have q2402 := (HeckeWeil.Money.Translate.unitP _ q2401 (HeckeWeil.Money.protectCut _ q2350 q2236 q812) :); have q2403 := (HeckeWeil.Money.protectCut _ q2400
       (HeckeWeil.Money.NormLemma.rr q2) HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper q2402 :); have q2404 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right (Nat.cast j)) _ _ _
       (HeckeWeil.Money.Bridge.right q2) (HeckeWeil.Money.Translate.yes _ _ q785 hj) q2403 :); have q2405 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q2387 q2389 q2404 :); have q2436 := (HeckeWeil.Money.protectCut _ q2435
       (HeckeWeil.Money.stepTL _ _ _ q2220 q2221) (HeckeWeil.Money.DB.mulNN _ _ q786 q812) :); have q2437 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right (Nat.cast d)) _ _ _ (HeckeWeil.Money.Bridge.right q374)
       (HeckeWeil.Money.protectCut _ q1242 q2436 q1250) q1273 :); have q2438 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q2429 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ q375
       (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q2087 q2028 _ q375 q2082)) q2437 :); have q2439 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTT _ _ _ q2405 q2416)
       (HeckeWeil.Money.stepLL _ _ _ q2423 q2438) :); have q2910 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.right (Nat.cast k)) HeckeWeil.Money.DB.onePos q2402 :);
       have q2917 := (HeckeWeil.Money.protectCut _ q2871 (HeckeWeil.Money.protectCut _ q2909) q2472 q2910 (@HeckeWeil.Money.Bridge.tangent _ q23 q1569 (@HeckeWeil.Money.Bridge.right q23) 128 (@HeckeWeil.Money.DB.Same.pos q16 q23 q1769
       (HeckeWeil.Money.DB.mulPP _ _ q2280 q787))) q1209 q2437 (@HeckeWeil.Money.Bridge.cmpLe _ q369 q370 (HeckeWeil.Money.Bridge.right q369) _ q15 q295 (HeckeWeil.Money.Bridge.right q15) q1531 q1182) q2415 q2404
       (HeckeWeil.Money.DB.mulLogP _ _ q2911) q2281 (HeckeWeil.Money.DB.mulPP _ _ q2280 q787) (HeckeWeil.Money.DB.mulLogP _ _ q1531) (HeckeWeil.Money.DB.mulLogP _ _ q2236) q2222
       (HeckeWeil.Money.DB.logPosLe _ _ q2220 q2221) q1041 q2324 q1960 q2912 q2913 q2914 q1961 q2915 HeckeWeil.Money.LogConst.upper Real.log_one (@Real.log_exp _) q2916 (HeckeWeil.Money.DB.powLog q14 20000000000) (HeckeWeil.Money.DB.powLog
       (Nat.cast d) 2) (HeckeWeil.Money.DB.powLog q1 2) (Real.log_exp q23) q1971 :); have q2918 := (HeckeWeil.Money.protectCut _ q2595 q2917 (HeckeWeil.Money.protectCut _ q2350 q2236 q812) :);
       have q2919 := (HeckeWeil.Money.protectCut _ q2587 (HeckeWeil.Money.NormLemma.rr q2) q2378 q2918 :); have q2920 := (HeckeWeil.Money.protectCut _ q2563 HeckeWeil.Money.LogConst.upper q2415 q1209
       (HeckeWeil.Money.Translate.twoP _ q2401 q2919) :); have q2921 := (HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q1140 1) _ _ _
       (HeckeWeil.Money.Bridge.right (Nat.cast k)) q1530 q2920 :); have q2922 := (HeckeWeil.Money.protectCut _ q2531 q2921 q1209 q2380 q2281 Real.log_one :); have q2923 := (HeckeWeil.Money.protectCut _ q2483 q2922
       (HeckeWeil.Money.DB.mulPP _ _ q2280 q787) :); have q2924 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q2029 _ q2475) (HeckeWeil.Money.payLeft _ _ _ q2029 _ q2477) q2923 :);
       have q2941 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q2453 q2473) (HeckeWeil.Money.stepTL _ _ _ q2924 q2940) :); have q2942 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q2320 q2382)
       (HeckeWeil.Money.stepTT _ _ _ q2439 q2941) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q2257 q2942) :)
     have q2945 := HeckeWeil.Money.Translate.yes _ _ q1991 (byContradiction q2944)
     have q2952 := fun (q2947 : 0 < q46) (q2948 : 0 ≤ q41) => have q2951 := (fun (q2949 : q8 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q2949 q2948) q2947 :); (HeckeWeil.Money.refuteLe _ _ q2951 :)
     have q2954 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 29)
     have q2955 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 29
     have q2956 := HeckeWeil.Money.NormLemma.qp_pow 9 0 30 999999999999999999999999999999 0 rfl
     have q2957 := HeckeWeil.Money.NormLemma.tr _ _ _ q2954 (HeckeWeil.Money.NormLemma.tr _ _ _ q2955 q2956)
     have q2958 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 30) q2957
     have q2959 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q2958
     have q2960 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999 0)
     have q2961 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 30) (HeckeWeil.Money.NormLemma.tr _ _ _ q2959 q2960)
     have q2962 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr τ) (@HeckeWeil.Money.NormLemma.tr _ _ q18 q864 (@HeckeWeil.Money.NormLemma.tr _ _ q18 (HeckeWeil.Money.NormLemma.ticomm q2 q176)
       (@HeckeWeil.Money.NormLemma.tiass _ q15 q2)))
     have q2963 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q2961 q2962
     have q2964 := HeckeWeil.Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q2963)
     have q2965 := HeckeWeil.Money.Translate.zceil (OfScientific.ofScientific 1 false 30 * (τ + q2 * Param.L u))
     have q2966 := HeckeWeil.Money.NormLemma.tr _ (-Int.cast ⌊-(OfScientific.ofScientific 1 false 30 * (τ + q2 * (q15 * 100)))⌋) _ q2965 (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q2964)
     have q2967 := HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q2966 (HeckeWeil.Money.NormLemma.rr 0)
     have q2968 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.nceil _) q2967
     have q2969 := HeckeWeil.Money.NormLemma.co Real.exp _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q2968)
     have q2970 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) q2969
     have q2971 := @congrArg _ Prop _ _ (LE.le q8) (Real.exp_neg (Nat.cast n))
     have q2972 := @mul_neg ℝ CommRing.toNonUnitalCommRing.toNonUnitalNonAssocCommRing.toNonUnitalNonAssocSemiring.toDistrib.toMul NonUnitalNonAssocRing.toHasDistribNeg (Nat.cast n) 1
     have q2973 := @mul_one ℝ instMulZeroOneClassOfSemiring.toMulOneClass (Nat.cast n)
     have q2974 := @congrArg _ ℝ _ _ Real.exp (Eq.trans q2972 (@congrArg _ ℝ _ _ Neg.neg q2973))
     have q2975 := @congrArg _ Prop _ _ (LE.le (q7 ^ n) :) (Eq.trans q2974 (Real.exp_neg (Nat.cast n)))
     have q2976 := @pow_le_pow_left₀ _ _ _ _ _ q216 q1515 (And.left q1511) (@And.right _ _ q1511) n
     have q2977 := LE.le.trans_eq q2976 (Eq.symm (Real.exp_nat_mul (-1) n))
     have q2978 := HeckeWeil.Money.Translate.yes _ _ q2970 (Eq.mpr (id q2971) (Eq.mp q2975 q2977))
     have q2983 := fun (q13 : ¬q10 ≤ Real.exp (-τ)) => have q183 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q182 q13) :); have q184 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.relax _ _ (Real.exp_pos
       (-τ))) q183 :); have q185 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q184) :); have q186 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q129 _ q146) q157 q185 :);
       have q199 := (HeckeWeil.Money.protectCut _ q198 q184 (HeckeWeil.Money.relax _ _ (Real.exp_pos q23)) :); have q200 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q199) :);
       have q201 := (HeckeWeil.Money.stepLL _ _ _ q186 (HeckeWeil.Money.payLe _ _ _ _ _ _ q156 q192 q200) :); have q1288 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q215 q199 q1287) :);
       have q1289 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q129 _ q191) q209 (HeckeWeil.Money.weakenEq _ _ q1288) :); have q1302 := (HeckeWeil.Money.stepLL _ _ _ q1289
       (HeckeWeil.Money.stepLL _ _ _ q1298 q1301) :); have q1315 := (HeckeWeil.Money.DB.logPosLt _ _ (Real.exp_pos (-τ)) q183 :); have q1316 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1311
       (HeckeWeil.Money.payRight _ _ _ q1310 _ q1314) q1315 :); have q1317 := (HeckeWeil.Money.stepLT _ _ _ q1304 (HeckeWeil.Money.stepTT _ _ _ q1309 q1316) :); have q1976 := (HeckeWeil.Money.DB.logPosLe _ _
       (HeckeWeil.Money.protectCut _ q1329 q199 q1513) (HeckeWeil.Money.Translate.yes _ _ q1514 q1975) :); have q1977 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1310 _ q1318)
       (HeckeWeil.Money.payRight _ _ _ q1310 _ q1323) q1976 :); have q1990 := (HeckeWeil.Money.protectCut _ q1989 (HeckeWeil.Money.protectCut _ q215 q199 q1287) q1512 :); have q2946 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ q1310 _ q1981) (HeckeWeil.Money.payRight _ _ _ q1310 _ q1983) (HeckeWeil.Money.DB.logPosLe _ _ q1990 q2945) :); have q2953 := (HeckeWeil.Money.protectCut _ q2952
       (HeckeWeil.Money.protectCut _ q215 q199 q1287) (HeckeWeil.Money.DB.evenNN q1 1) :); have q2979 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1000000000 _ _ q1310 _
       (@HeckeWeil.Money.payRight 1000000000 _ q1322 q45 _ (@HeckeWeil.Money.payLeft 1000000000 q50 q206 q139 _ q203))) (@HeckeWeil.Money.payRight 1000000000 _ q58 q1310 q56 (@HeckeWeil.Money.payRight 1000000000 _ q57 q45 q56 q135))
       (HeckeWeil.Money.DB.logPosLe _ _ q2953 q2978) :); have q2980 := (HeckeWeil.Money.stepLL _ _ _ q1977 (HeckeWeil.Money.stepLL _ _ _ q2946 q2979) :); have q2981 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q201 q1302)
       (HeckeWeil.Money.stepTL _ _ _ q1317 q2980) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q143 q2981) :)
     exact Eq.mpr (id q4) (Eq.mpr (id q12) (byContradiction q2983)))

end LocParams

namespace Packet

set_option maxHeartbeats 4000000 in
lemma clustered [NeZero d] [NeZero m] {H : Packet E d j} {P}
    (h : H.Clear P) (hp : LocParams u d j k ε τ R)
    (hd : d ≤ u.D) (hm : (m:ℝ) ≤ mMax u)
    (e : AutC) (hs : E.slack (.inf e) ^ 1000 ≤ u.L)
    (hc : ∀ i l, ‖e (H.test P m k i l)‖ ≤ sharp u (j+k))
    {src dst : Leaf d j k → Grid u.D}
    (hsrc : ∀ l, (src l).val = E.auto e l.1.1.val)
    (hdst : ∀ i, (dst i).val = E.auto e (P + i.1.1.val)) :
    Clustered src dst ((H.test P m k).map e) ε R τ := by
  rcases le_total 1 R with hR|hR
  · exact clustered_large _ _ _ hp.eps_pos.le hR
  let F : Focus E := ⟨e, buffer ε R, by (set_option backward.isDefEq.respectTransparency false in
                                         have q7 := fun (q2 : R * ε ≤ 0) (q3 : 0 < ε) => have q6 := (fun (q4 : 0 < R) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q4 q3) q2 :); (HeckeWeil.Money.refuteLt _ _ q6 :)
                                         have q12 := fun (q8 : HeckeWeil.Money.NormLemma.qp 0 999999 * (R * ε) ≤ 0) => have q11 := (fun (q9 : 0 < R * ε) => have q10 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 999999
                                           (R * ε)) q9 :); (HeckeWeil.Money.absurdLt _ _ q10 q8 :) :); (HeckeWeil.Money.refuteLt _ _ q11 :)
                                         have q13 := (by linarith : (ε * R / 10 ^ 6 = ε * R * (10 ^ 6)⁻¹ :))
                                         have q14 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
                                         have q15 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
                                         have q16 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
                                         have q17 := HeckeWeil.Money.NormLemma.tr _ _ _ q14 (HeckeWeil.Money.NormLemma.tr _ _ _ q15 q16)
                                         have q18 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q17
                                         have q19 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q18) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
                                         have q20 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.ticomm ε R) q19
                                         have q21 := HeckeWeil.Money.NormLemma.ticomm (R * ε) (HeckeWeil.Money.NormLemma.qp 0 999999)
                                         have q22 := HeckeWeil.Money.NormLemma.tr _ _ _ q13 (HeckeWeil.Money.NormLemma.tr _ _ _ q20 q21)
                                         have q23 := HeckeWeil.Money.Translate.r_lt _ (buffer ε R) _ _ (HeckeWeil.Money.NormLemma.rr 0) q22
                                         have q27 := fun (q1 : ¬0 < buffer ε R) => have q24 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q23 q1) :); have q25 := (HeckeWeil.Money.protectCut _ q7
                                           (HeckeWeil.Money.protectCut _ q12 q24) (LocParams.eps_pos hp) :); (HeckeWeil.Money.badPair _ _ (LocParams.radius_pos hp) q25 :)
                                         exact byContradiction q27),
    by (set_option backward.isDefEq.respectTransparency false in
        have q2 := HeckeWeil.Money.payLeaf 30760000 61520000 (Real.log 1)
        let q3 := HeckeWeil.Money.scale 30760000 (Real.log (R * ε))
        let q4 := q3 + HeckeWeil.Money.scale 30760000 (Real.log R)
        have q5 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2945633330828 1 + HeckeWeil.Money.scale 4249939880000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q4 _ q2)
        let q6 := Real.log (HeckeWeil.Money.NormLemma.qp 0 999999 * (R * ε))
        let q7 := HeckeWeil.Money.scale 30760000 (Real.log ε) + HeckeWeil.Money.scale 30760000 q6
        let q8 := q7 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 30760000 (Real.log
          (HeckeWeil.Money.NormLemma.qp 15624 0))))
        have q9 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q8 _ q5) (@HeckeWeil.Money.payZero 61520000 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
        have q10 := HeckeWeil.Money.payLeaf 0 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
        have q11 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q10
        have q12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2945633330828 1 + HeckeWeil.Money.scale 4249939880000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 30760000 (Real.log 1) + q4)) _
          (HeckeWeil.Money.payRight _ _ _ q7 _ q11)
        have q13 := HeckeWeil.Money.payLeaf 30760000 30760000 (Real.log 1)
        have q14 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2945633330828 1 + HeckeWeil.Money.scale 4249939880000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q4 _ q13)
        have q15 := HeckeWeil.Money.payLeft _ _ _ (q7 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log
          (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))) _ q14
        have q16 := HeckeWeil.Money.payLeaf 0 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))
        have q17 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q16
        have q18 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ q17
        let q19 := HeckeWeil.Money.scale 61520000 (Real.log 1) + q4
        let q20 := HeckeWeil.Money.scale 2945633330828 1 + HeckeWeil.Money.scale 4249939880000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q19
        have q21 := HeckeWeil.Money.payRight _ _ _ q20 _ (HeckeWeil.Money.payRight _ _ _ q7 _ q18)
        have q22 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q15 (HeckeWeil.Money.payNeg _ _ _ _ q21)
        have q23 := HeckeWeil.Money.payLe _ _ _ _ _ _ q12 q22 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 999999))
        have q24 := HeckeWeil.Money.payLeaf 4249755320000 184560000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
        have q25 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2945633330828 1) _ q24
        let q26 := q7 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log
          (HeckeWeil.Money.NormLemma.qp 15624 0))))
        have q27 := HeckeWeil.Money.payLeft _ _ _ q26 _ (HeckeWeil.Money.payLeft _ _ _ q19 _ q25)
        let q28 := HeckeWeil.Money.scale 2945633330828 1 + HeckeWeil.Money.scale 4249755320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q19
        have q29 := HeckeWeil.Money.payScale 30760000 6 (q28 + q26) (q20 + q26) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q27
        have q30 := HeckeWeil.Money.payLeaf 0 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
        have q31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q30
        have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ q31
        have q33 := HeckeWeil.Money.payRight _ _ _ q20 _ (HeckeWeil.Money.payRight _ _ _ q7 _ q32)
        have q34 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q16
        have q35 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ q34
        have q36 := HeckeWeil.Money.payRight _ _ _ q28 _ (HeckeWeil.Money.payRight _ _ _ q7 _ q35)
        have q37 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q29 q33) q36 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 999999 1 6 15624 rfl))
        have q38 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log ε)) _ (HeckeWeil.Money.payLeaf 0 30760000 q6)
        have q39 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0
          (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q38
        have q40 := HeckeWeil.Money.payLeaf 30760000 30760000 (Real.log (R * ε))
        have q41 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log R)) _ q40
        have q42 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61520000 (Real.log 1)) _ q41
        have q43 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2945633330828 1 + HeckeWeil.Money.scale 4249755320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q42
        let q44 := HeckeWeil.Money.scale 0 q6
        let q45 := HeckeWeil.Money.scale 30760000 (Real.log ε) + q44 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log
          (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
        have q46 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 30760000 _ _ q28 _ (@HeckeWeil.Money.payRight 30760000 _ _ _ _ (@HeckeWeil.Money.payLeft 30760000 _ _ _ _ q10))) (HeckeWeil.Money.payLeft _ _ _ q45 _ q43)
        have q47 := HeckeWeil.Money.relax _ _ HeckeWeil.Money.DB.onePos
        have q48 := (by linarith : (ε * R / 10 ^ 6 = ε * R * (10 ^ 6)⁻¹ :))
        have q49 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
        have q50 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
        have q51 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
        have q52 := HeckeWeil.Money.NormLemma.tr _ _ _ q49 (HeckeWeil.Money.NormLemma.tr _ _ _ q50 q51)
        have q53 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q52
        have q54 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q53) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
        have q55 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.ticomm ε R) q54
        have q56 := HeckeWeil.Money.NormLemma.ticomm (R * ε) (HeckeWeil.Money.NormLemma.qp 0 999999)
        have q57 := HeckeWeil.Money.NormLemma.tr _ _ _ q48 (HeckeWeil.Money.NormLemma.tr _ _ _ q55 q56)
        have q58 := HeckeWeil.Money.Translate.r_le (buffer ε R) _ _ _ q57 (HeckeWeil.Money.NormLemma.rr 1)
        have q62 := HeckeWeil.Money.payLeaf 30760000 30760000 (Real.log R)
        have q63 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 61520000 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q3 _ q62)
        have q64 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2945633330828 1 + HeckeWeil.Money.scale 4249755320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q63
        have q65 := HeckeWeil.Money.payLeaf 30760000 30760000 (Real.log ε)
        have q66 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log
          (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q65)
        let q67 := q3 + HeckeWeil.Money.scale 61520000 (Real.log R)
        let q68 := HeckeWeil.Money.scale 61520000 (Real.log 1) + q67
        let q69 := HeckeWeil.Money.scale 2945633330828 1 + HeckeWeil.Money.scale 4249755320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q68
        have q70 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q64) (HeckeWeil.Money.payRight _ _ _ q69 _ q66)
        have q71 := HeckeWeil.Money.DB.mulPP _ _ (LocParams.radius_pos hp) (LocParams.eps_pos hp)
        have q72 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q71)
        have q73 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q43) q70 q72
        have q76 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4249755320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 2945633330828 1)
        let q77 := HeckeWeil.Money.scale 61520000 (Real.log ε) + q44
        let q78 := q77 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log
          (HeckeWeil.Money.NormLemma.qp 15624 0))))
        have q79 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payLeft _ _ _ q68 _ q76)
        let q80 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4249755320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q68 + q78
        have q81 := HeckeWeil.Money.payScale 424993988 6931 q80 (q69 + q78) 1 q79
        have q82 := HeckeWeil.Money.payLeaf 4249755320000 4249939880000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
        have q83 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q82
        have q84 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payLeft _ _ _ q68 _ q83)
        let q85 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 8499695200000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q68 + q78
        have q86 := HeckeWeil.Money.payScale 424993988 10000 q80 q85 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q84
        have q87 := HeckeWeil.Money.payLt _ _ _ _ _ _ q81 q86 HeckeWeil.Money.LogConst.lower
        have q88 := HeckeWeil.Money.payLeaf 4250368410000 4249326790000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
        have q89 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q88
        have q90 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payLeft _ _ _ q68 _ q89)
        let q91 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4250368410000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q68 + q78
        have q92 := HeckeWeil.Money.payScale 424932679 10000 q91 q85 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q90
        let q93 := HeckeWeil.Money.scale 2945633330828 1 + HeckeWeil.Money.scale 4250368410000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q68 + q78
        have q94 := HeckeWeil.Money.payScale 424932679 6932 q91 q93 1 (@HeckeWeil.Money.payLeft 2945633330828 _ _ q78 _ (@HeckeWeil.Money.payLeft 2945633330828 _ _ q68 _ (@HeckeWeil.Money.payLeft 2945633330828 _ _ _ _
          (HeckeWeil.Money.payLeaf 0 2945633330828 1))))
        have q95 := HeckeWeil.Money.payLt _ _ _ _ _ _ q92 q94 HeckeWeil.Money.LogConst.upper
        have q96 := HeckeWeil.Money.payLeaf 4249939880000 428530000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
        have q97 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2945633330828 1) _ q96
        have q98 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payLeft _ _ _ q68 _ q97)
        let q99 := HeckeWeil.Money.scale 2945633330828 1 + HeckeWeil.Money.scale 4249939880000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q68
        let q100 := q99 + q78
        have q101 := HeckeWeil.Money.payScale 10000 42853 q100 q93 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q98
        have q102 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q30
        have q103 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ q102
        have q104 := HeckeWeil.Money.payRight _ _ _ q99 _ (HeckeWeil.Money.payRight _ _ _ q77 _ q103)
        let q105 := q77 + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 30760000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 30760000 (Real.log
          (HeckeWeil.Money.NormLemma.qp 15624 0))))
        have q106 := HeckeWeil.Money.payScale 10000 3076 q100 (q99 + q105) (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) q104
        have q107 := HeckeWeil.Money.LogConst.powBound 1 15624 42853 3076 rfl
        have q108 := HeckeWeil.Money.stepTL _ _ _ q95 (HeckeWeil.Money.payLe _ _ _ _ _ _ q101 q106 q107)
        have q111 := HeckeWeil.Money.DB.logPosLt _ _ (LocParams.eps_pos hp) (LocParams.eps_lt hp)
        have q112 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 30760000 q8 _ _ _ (@HeckeWeil.Money.payLeft 30760000 q7 _ _ _ (@HeckeWeil.Money.payLeft 30760000 _ _ _ _ q65))) (@HeckeWeil.Money.payLeft 30760000 _ q99 q8 _
          (@HeckeWeil.Money.payRight 30760000 _ q68 _ _ (@HeckeWeil.Money.payLeft 30760000 _ _ q67 _ q13))) q111
        have q113 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2945633330828 1 + HeckeWeil.Money.scale 4249939880000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q63
        have q114 := HeckeWeil.Money.payLeaf 61520000 30760000 (Real.log 1)
        have q115 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2945633330828 1 + HeckeWeil.Money.scale 4249939880000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q4 _ q114)
        have q116 := HeckeWeil.Money.DB.logPosLe _ _ (LocParams.radius_pos hp) hR
        have q117 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q8 _ q113) (HeckeWeil.Money.payLeft _ _ _ q8 _ q115) q116
        have q121 := fun (q1 : ¬buffer ε R ≤ 1) => have q59 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q58 q1) :); have q60 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q47 q59) :);
          have q61 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q28 _ q39) q46 (HeckeWeil.Money.weakenEq _ _ q60) :); have q74 := (HeckeWeil.Money.stepLL _ _ _ q37 (HeckeWeil.Money.stepLL _ _ _ q61 q73) :);
          have q75 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q9 q23) q74 :); have q109 := (HeckeWeil.Money.DB.logPosLt _ _ HeckeWeil.Money.DB.onePos q59 :); have q110 := (HeckeWeil.Money.payLt _ _ _ _ _ _
          (@HeckeWeil.Money.payLeft 30760000 _ q99 q105 _ (@HeckeWeil.Money.payRight 30760000 _ q68 _ _ (@HeckeWeil.Money.payLeft 30760000 _ _ q67 _ q13))) (@HeckeWeil.Money.payRight 30760000 q105 _ _ q6
          (@HeckeWeil.Money.payLeft 30760000 q77 _ _ q6 (@HeckeWeil.Money.payRight 30760000 q44 _ _ q6 (HeckeWeil.Money.payLeaf 0 30760000 q6)))) q109 :); have q118 := (HeckeWeil.Money.stepTT _ _ _ q110
          (HeckeWeil.Money.stepTL _ _ _ q112 q117) :); have q119 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q87 q108) q118 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q75 q119) :)
        exact byContradiction q121)⟩
  obtain ⟨n,hn,herr⟩ := hp.numerics hR hd H.j_pos hm F hs rfl
  have hr : 2 * F.r ≤ F.b := by unfold Focus.r; (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 let q3 := 2 * (F.b / Focus.s F ^ 40)
                                                 have q4 := RankCircuits.Mist.Rule.scale_row (Real.log (RankCircuits.Mist.Rule.nat 2)) 100000
                                                 let q5 : ℝ := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
                                                 let q6 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69314 q5)
                                                 let q7 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69315 q5)
                                                 let q8 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (Focus.s F) 40
                                                 let q9 : ℝ := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log F.b) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))
                                                 let q10 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit F.b q8
                                                 let q11 := Real.log q10
                                                 let q12 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q9 q11
                                                 let q13 : ℝ := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2)) q11
                                                 let q14 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) q10
                                                 let q15 := Real.log q14
                                                 let q16 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q13 q15
                                                 let q17 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q15 (Real.log F.b)
                                                 let q18 : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit) := { base := 374804225675, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 9
                                                                                                                    (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1
                                                                                                                    (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => RankCircuits.Mist.Rule.scale 100000 (Real.log
                                                                                                                    (RankCircuits.Mist.Rule.nat 2))) fun h => Real.log (RankCircuits.Mist.Rule.nat 2))
                                                                                                                    (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => RankCircuits.Mist.Rule.scale 69314 q5)
                                                                                                                    (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => q5) fun h => q6)))
                                                                                                                    (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                                                                    RankCircuits.Mist.Rule.scale 69315 q5) fun h => q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => Real.log q8)
                                                                                                                    (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => Real.log (Focus.s F)) fun h => Real.log
                                                                                                                    (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => Real.log F.b)
                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => q9) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => q12) fun h => q11)))
                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => q13) fun h => q16) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17
                                                   (fun h => q15) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => q17) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2))
                                                   (Real.log (Focus.s F)))))) }
                                                 have q19 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 0 (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) 374804225675 rfl rfl
                                                 have q20 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 1 (Real.log (RankCircuits.Mist.Rule.nat 2)) 374804225675 rfl rfl
                                                 have q21 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q19 _ _ q20 _ _ q4
                                                 have q22 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q21) 39
                                                 have q23 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 4 q6 374804225675 rfl rfl
                                                 have q24 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 2 (RankCircuits.Mist.Rule.scale 69314 q5) 374804225675 rfl rfl
                                                 have q25 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69314 q5)
                                                 have q26 := RankCircuits.Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ q19 q25
                                                 have q27 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 4))
                                                   (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 0)))) q26
                                                 have q28 := RankCircuits.Tropic.Lin.rzTimes _ _ _ q27 2703285
                                                 have q29 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q18 _ (@RankCircuits.Tropic.Lin.rscale _ q18 _ _
                                                   (@RankCircuits.Tropic.spot_intro _ q18 2 _ 374804225675 rfl rfl) q5 _ (@RankCircuits.Tropic.spot_intro _ q18 3 q5 374804225675 rfl rfl) 1 69314
                                                   (@RankCircuits.Mist.Rule.scale_row q5 69314)) 2703285) _ q28
                                                 have q30 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 5 (RankCircuits.Mist.Rule.scale 69315 q5) 374804225675 rfl rfl
                                                 have q31 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 3 q5 374804225675 rfl rfl
                                                 have q32 := RankCircuits.Tropic.Lin.rscale RankCircuits.Mist.kit q18 (RankCircuits.Mist.Rule.scale 69315 q5) (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 5)) q30 q5
                                                   (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 3)) q31 1 69315 (RankCircuits.Mist.Rule.scale_row q5 69315)
                                                 have q33 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 5)) 1)
                                                   (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 3)) 69315))) q32
                                                 have q34 := RankCircuits.Tropic.Lin.rzTimes _ _ _ q33 2703246
                                                 have q35 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 6 q7 374804225675 rfl rfl
                                                 have q36 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Mist.Rule.scale 100000 (Real.log (RankCircuits.Mist.Rule.nat 2))) (RankCircuits.Mist.Rule.scale 69315 q5)
                                                 have q37 := RankCircuits.Tropic.Lin.radd _ _ _ _ q35 _ _ q30 _ _ q19 q36
                                                 have q38 := RankCircuits.Tropic.Lin.rzTimes RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 6))
                                                   (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 5))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 0)))) q37 2703246
                                                 have q39 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 7 (Real.log q8) 374804225675 rfl rfl
                                                 have q40 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 8 (Real.log (Focus.s F)) 374804225675 rfl rfl
                                                 have q41 := RankCircuits.Tropic.Lin.rscale RankCircuits.Mist.kit q18 (Real.log q8) (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 7)) q39 (Real.log (Focus.s F))
                                                   (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 8)) q40 1 40 (RankCircuits.Mist.Rule.log_pow (Focus.s F) 40)
                                                 have q42 := RankCircuits.Tropic.Lin.rzTimes RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                   (Nat.pow 374804225675 7)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 8)) 40))) q41 100000
                                                 have q43 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q34 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q38 _ q42)
                                                 have q44 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q22 _ q29) _ q43
                                                 have q45 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q18 _ (@RankCircuits.Tropic.Lin.radd _ q18 _ _
                                                   (@RankCircuits.Tropic.spot_intro _ q18 9 _ 374804225675 rfl rfl) _ _ q39 _ _ (@RankCircuits.Tropic.spot_intro _ q18 10 _ 374804225675 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q8))) 100000
                                                 have q46 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 13 q12 374804225675 rfl rfl
                                                 have q47 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 14 q11 374804225675 rfl rfl
                                                 have q48 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 12 q9 374804225675 rfl rfl
                                                 have q49 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q9 q11
                                                 have q50 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q18 q12 (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 13)) q46 q11 (RankCircuits.Tropic.Pack.spot
                                                   (Nat.pow 374804225675 14)) q47 q9 (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 12)) q48 q49
                                                 have q51 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 13))
                                                   (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 14))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 12)))) q50
                                                 have q52 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q18 _ (@RankCircuits.Tropic.Lin.radd _ q18 _ _
                                                   (@RankCircuits.Tropic.spot_intro _ q18 11 _ 374804225675 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q18 9 _ 374804225675 rfl rfl) q9 _
                                                   (@RankCircuits.Tropic.spot_intro _ q18 12 q9 374804225675 rfl rfl) rfl) 100000) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q51 100000)
                                                 have q53 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 16 q16 374804225675 rfl rfl
                                                 have q54 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 17 q15 374804225675 rfl rfl
                                                 have q55 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 15 q13 374804225675 rfl rfl
                                                 have q56 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q13 q15
                                                 have q57 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q18 q16 (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 16)) q53 q15 (RankCircuits.Tropic.Pack.spot
                                                   (Nat.pow 374804225675 17)) q54 q13 (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 15)) q55 q56
                                                 have q58 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 16))
                                                   (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 17))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 15)))) q57
                                                 have q59 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q18 _ (@RankCircuits.Tropic.Lin.radd _ q18 _ _ q20 q11 _ q47 q13 _
                                                   (@RankCircuits.Tropic.spot_intro _ q18 15 q13 374804225675 rfl rfl) rfl) 100000) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q58 100000)
                                                 have q60 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 18 q17 374804225675 rfl rfl
                                                 have q61 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 11 (Real.log F.b) 374804225675 rfl rfl
                                                 have q62 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q15 (Real.log F.b)
                                                 have q63 := RankCircuits.Tropic.Lin.radd _ _ _ _ q60 _ _ q61 _ _ q54 q62
                                                 have q64 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 18))
                                                   (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 11))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 17)))) q63
                                                 have q65 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 19 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log
                                                   (Focus.s F))) 374804225675 rfl rfl
                                                 have q66 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log (Focus.s F))
                                                 have q67 := RankCircuits.Tropic.Lin.radd _ _ _ _ q65 _ _ q40 _ _ q20 q66
                                                 have q68 := RankCircuits.Tropic.Lin.rzTimes RankCircuits.Mist.kit q18 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 19))
                                                   (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 1)))) q67 4000000
                                                 have q69 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q64 100000) _ q68
                                                 have q70 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q45 _ q52) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q59 _ q69)
                                                 have q71 := RankCircuits.Tropic.Lin.ofZero _ _ true q6 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q44 _ q70)
                                                 have q72 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q18 10 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 374804225675 rfl rfl
                                                 have q73 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                 have q74 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q18 true q6 true (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.Pack.spot
                                                   (Nat.pow 374804225675 10)) q72 (RankCircuits.Tropic.Step.of_zero _ _ true q73)
                                                 have q75 := RankCircuits.Tropic.Lin.times RankCircuits.Mist.kit q18 true q6 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 10))) q74 100000
                                                 have q76 := RankCircuits.Tropic.Step.sign_cover RankCircuits.Mist.kit q7 RankCircuits.Mist.Rule.log_two_upper
                                                 have q77 := RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q18 true q6 true q7 (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 6)) q35 q76
                                                 have q78 := RankCircuits.Tropic.Lin.times RankCircuits.Mist.kit q18 true q6 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 6))) q77 2703246
                                                 have q79 := RankCircuits.Tropic.Lin.plus RankCircuits.Mist.kit q18 true q6 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                   (Nat.pow 374804225675 10))) 100000) q75 (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 6))) 2703246) q78
                                                 have q80 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit F.b q8
                                                 let q83 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q14 F.b
                                                 have q84 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q14 F.b
                                                 have q88 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) F.b
                                                 have q90 := fun (q87 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false F.b) => @Iff.mp (0 < F.b) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true F.b) q88
                                                   (@Focus.pos E F) (RankCircuits.Tropic.Step.sign_cover _ _ q87)
                                                 have q107 := @Iff.mp (0 < F.b) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true F.b) q88 (@Focus.pos E F)
                                                 have q113 := @Eq.refl ℝ (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)
                                                 have q114 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q8 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8) q113 true false
                                                 have q115 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit (Focus.s F) q8 20 rfl
                                                 have q116 := RankCircuits.Tropic.Step.prod_sign _ _ _ q10 q80 _ _ (byContradiction q90) (Iff.mpr q114 q115)
                                                 have q120 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) (Focus.s F)
                                                 have q121 := @Iff.mp (2 ≤ Focus.s F) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2)
                                                   (Focus.s F))) q120 (@Focus.two E F)
                                                 have q129 := fun (q1 : ¬q3 ≤ F.b) => have q86 := (fun (q82 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q83) => have q85 := (@Iff.mpr (q3 ≤ F.b)
                                                   (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q83) q84 q82 :); (q1 q85 :) :); have q94 := (fun (q81 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q10) =>
                                                   have q91 := (RankCircuits.Tropic.Step.prod_right RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) q10 q14 rfl q81 :);
                                                   have q92 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q14 true q91 :); (RankCircuits.Mist.Rule.bridge_pn q14 F.b false q86 (byContradiction q90) q92 :) :);
                                                   have q95 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q12 false (RankCircuits.Mist.Rule.log_mul _ _ _ q80 q94) :);
                                                   have q96 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _ q46 q95 :); have q97 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot
                                                   (Nat.pow 374804225675 13)) q96 100000 :); have q101 := (fun (q98 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q14) =>
                                                   have q99 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q14 true q98 :); (RankCircuits.Mist.Rule.bridge_pn q14 F.b false q86 (byContradiction q90) q99 :) :);
                                                   have q102 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q16 false (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q101) :);
                                                   have q103 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _ q53 q102 :); have q104 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot
                                                   (Nat.pow 374804225675 16)) q103 100000 :); have q105 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q97 _ q104 :); have q109 := (fun
                                                   (q106 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q17) => RankCircuits.Mist.Rule.bridge_s _ _ false q86 q107 (RankCircuits.Tropic.Step.sign_cover _ _ q106) :);
                                                   have q110 := (RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q18 true q6 false q17 (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 18)) q60 (byContradiction q109) :);
                                                   have q111 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 18)) q110 100000 :); have q119 := (fun
                                                   (q112 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Mist.Rule.nat 2)) => have q117 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q14 rfl _ false q112 q116 :);
                                                   (RankCircuits.Mist.Rule.bridge_pn q14 F.b false q86 (byContradiction q90) q117 :) :); have q122 := (RankCircuits.Mist.Rule.bridge_lr (RankCircuits.Mist.Rule.nat 2)
                                                   (Focus.s F) false q121 q119 :); have q123 := (RankCircuits.Tropic.Lin.ofGood RankCircuits.Mist.kit q18 true q6 true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log
                                                   (RankCircuits.Mist.Rule.nat 2)) (Real.log (Focus.s F))) (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 19)) q65 q122 :); have q124 := (RankCircuits.Tropic.Lin.times _ _ _ _
                                                   (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 19))) q123 4000000 :); have q125 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q111 _ q124 :);
                                                   have q126 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q105 _ q125 :); have q127 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q71 _ q79) _ q126 :);
                                                   (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q18 true q6 true (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 4))
                                                      (@RankCircuits.Tropic.spot_intro _ _ 4 _ 374804225675 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                      (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                      (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                      (Nat.pow 374804225675 1)) 100000)))) 39) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                      (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 2)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                      (Nat.pow 374804225675 3)) 69314))) 2703285) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                      (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 4)) (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                      (Nat.pow 374804225675 0))))) 2703285))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                      (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 5)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                      (Nat.pow 374804225675 3)) 69315)))) 2703246) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                      (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 5))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                      (Nat.pow 374804225675 0)))) 2703246) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                      (Nat.pow 374804225675 7)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 8)) 40))) 100000))))
                                                      (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                      (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 9)) (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 7))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                      (Nat.pow 374804225675 10))))) 100000) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                      (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 11)) (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 9))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                      (Nat.pow 374804225675 12)))) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                      (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 13)) (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 14))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                      (Nat.pow 374804225675 12))))) 100000))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                                                      (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 14))) (RankCircuits.Tropic.Pack.swap
                                                      (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 15)))) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                      (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 17))) (RankCircuits.Tropic.Pack.swap
                                                      (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 15))))) 100000)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                      (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 18)) (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 11)))
                                                      (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 17))))) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                                                      (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 19)) (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 8))) (RankCircuits.Tropic.Pack.swap
                                                      (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 1)))) 4000000))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                      (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 10))) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                      (Nat.pow 374804225675 6))) 2703246))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                      (Nat.pow 374804225675 13)) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 16)) 100000)) (RankCircuits.Tropic.Pack.plus
                                                      (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 18)) 100000) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                      (RankCircuits.Tropic.Pack.spot (Nat.pow 374804225675 19))) 4000000)))) q127 2703284 (@RankCircuits.Tropic.checked _ q18 _ 374804225675 rfl rfl) RankCircuits.Mist.Rule.log_two_lower :)
                                                 exact byContradiction q129)
  apply clustered_of_local _ _ _ hp.eps_pos hp.eps_lt hp.radius_pos hR F.r_pos hr
  intro Q
  obtain ⟨Q,rfl⟩ := (E.auto e).surjective Q
  obtain ⟨M,hM,hM'⟩ := F.approximate m h Q n hc
  refine ⟨M.map e, ?_, ?_⟩
  · rw [card_leaf, show (M.map e).rank = M.rank from rank_map e.toRingHom M]
    apply (Nat.cast_le.mpr hM).trans
    push_cast
    exact hn
  · intro i l hi hl
    rw [hdst, dist_eq_norm, ← map_sub] at hi
    rw [hsrc, dist_eq_norm, ← map_sub] at hl
    rw [Matrix.map_apply, Matrix.map_apply, ← map_sub]
    apply (hM' i l hi hl).trans
    rw [card_leaf]
    push_cast
    exact herr

lemma localizes [NeZero d] [NeZero m] {H : Packet E d j} {P} {K : Amb}
    (h : H.Clear P) (hp : LocParams u d j k ε τ R)
    (hd : d ∣ u.D) (hP : P ∈ grid u.D) (hm : (m:ℝ) ≤ mMax u)
    (hs : ∀ e, E.slack (.inf e) ^ 1000 ≤ u.L)
    (hc : ∀ (e : AutC) i l, ‖e (H.test P m k i l)‖ ≤ sharp u (j+k))
    {ι : Type} [Fintype ι] (a : ι ≃ Leaf d j k) (A : Matrix ι ι K)
    (ha : ∀ i l, (A i l : ℂ) = H.test P m k (a i) (a l)) :
    Localizes E u (fun i => (a i).1.1) P ε τ R A := by
  intro e
  have he Q (hq : Q ∈ grid u.D) : E.auto e Q ∈ grid u.D := by
    rw [mem_grid, ← map_nsmul, mem_grid.mp hq,map_zero]
  let s (t : Grid d) : Grid u.D := ⟨_, he _ (grid_mono hd t.property)⟩
  let z (t : Grid d) : Grid u.D := ⟨_, he _ (add_mem hP (grid_mono hd t.property))⟩
  obtain ⟨l,hl,F,hF,hF'⟩ := clustered h hp (Nat.le_of_dvd u.D_pos hd) hm e (hs e)
    (hc e) (src := fun i => s i.1.1) (dst := fun i => z i.1.1)
    (fun _ => rfl) (fun _ => rfl)
  refine ⟨l ∘ s, l ∘ z, ?_, fun t => hl (s t), ?_, F.submatrix a a, ?_, ?_⟩
  · intro hp0
    have : s = z := by ext t; simp [s,z,hp0]
    rw [this]
  · intro t
    rw [add_comm]
    exact hl (z t)
  · rwa [Matrix.rank_submatrix, Fintype.card_congr a]
  · intro i j
    rw [ha]
    exact hF' (a i) (a j)

end Packet
end OAI.NumberTheory.ShaFiniteness.Jets
