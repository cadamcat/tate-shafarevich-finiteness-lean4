-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Chi.Cover
public import OAI.NumberTheory.ShaAV.SF.Activation.Quiet

/- Modified from ShaFiniteness.Chi.Quiet; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Activation.SceneV
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

set_option maxHeartbeats 4000000 in
/-- Shift through charge, using only the ordinary budget. -/
lemma quiet (low : c.initial.mass ≤ scale c.q * u.L ^ 4)
    {Y : c.Flag} (seed : c.Pulse Y) : c.Quiet Y := by
  obtain ⟨m⟩ : Nonempty c.Duo := inferInstance
  refine ⟨_, fun w => mul_nonneg u.L_pos.le (m.leakage w 0).leak_nonneg,
    m.leak_ave _ low, fun w a => ?_⟩
  rw [← c.iris_day, ← c.iris_day, c.wind_iris]
  have o := m.destination w
  obtain ⟨n,p⟩ := m.orthos seed w
  refine ((m.leakage w a).transport_push (c.day w).grade o.eq n p ?_ ?_).trans
    (add_le_add (by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qqi1 qqi2
                     let qq2 := scale c.q * ParamV.P u
                     let qq3 := u.base
                     let qq5 := Real.log (Nat.cast (Param.r qq3))
                     let qq6 := HeckeWeil.Money.NormLemma.qp 99 0 * qq5
                     let qq7 := HeckeWeil.Money.scale 1 qq6
                     let qq8 := HeckeWeil.Money.scale 100 qq5
                     let qq9 : ℝ := Nat.cast qq3.t
                     let qq10 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq9)
                     let qq11 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq9
                     let qq15 := qq6 ^ HeckeWeil.Money.NormLemma.qp 6 49
                     let qq17 := qq15⁻¹
                     let qq18 := ParamV.P u * scale c.q
                     let qq19 := qq17 * qq18
                     let qq20 := Real.log qq19
                     let qq21 := Real.log qq17
                     let qq22 := Real.log qq18
                     let qq27 := Real.log qq9
                     let qq35 := qq6 ^ HeckeWeil.Money.NormLemma.qp 0 9
                     let qq36 := qq35⁻¹
                     let qq37 := qq36 * qq18
                     let qq41 := Real.log qq15
                     let qq44 := Real.log qq36
                     let qq45 := Real.log qq35
                     let qq48 := HeckeWeil.Money.scale 40960000 (Real.log qq5)
                     let qq49 := HeckeWeil.Money.scale 81920000 (Real.log 1) + qq48
                     let qq50 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq49
                     let qq51 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq50
                     let qq52 := Real.log qq6
                     let qq53 := HeckeWeil.Money.scale 143360000 qq52
                     let qq54 := qq53 + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                     have qq55 := HeckeWeil.Money.payLeaf 1024000000 1024000000 qq45
                     let qq56 := HeckeWeil.Money.scale 1024000000 qq22
                     have qq57 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1024000000 qq44 + qq56) _ qq55
                     have qq58 := HeckeWeil.Money.payRight _ _ _ qq51 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq57)
                     let qq59 := Real.log qq37
                     let qq60 := HeckeWeil.Money.scale 1024000000 qq59
                     let qq61 := HeckeWeil.Money.scale 1024000000 qq41
                     let qq62 := qq60 + qq61
                     let qq63 := HeckeWeil.Money.scale 1024000000 qq21
                     let qq64 := HeckeWeil.Money.scale 1024000000 qq20
                     let qq65 := qq64 + HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                     let qq66 := Real.log qq11
                     let qq67 := HeckeWeil.Money.scale 40960000 qq66
                     let qq68 := qq67 + HeckeWeil.Money.scale 40960000 qq27
                     let qq69 := qq68 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                     let qq70 := qq62 + (qq63 + qq65) + qq69
                     have qq71 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq70 _ qq58)
                     let qq72 := HeckeWeil.Money.scale 2048000000 qq45
                     have qq73 := HeckeWeil.Money.payRight _ _ _ qq72 _ (@HeckeWeil.Money.payLeft 1024000000 _ _ qq56 qq44 (@HeckeWeil.Money.payLeaf 1024000000 1024000000 qq44))
                     have qq74 := HeckeWeil.Money.payRight _ _ _ qq51 _ (HeckeWeil.Money.payRight _ _ _ qq54 _ qq73)
                     have qq76 := HeckeWeil.Money.payLeft _ _ _ qq69 _ (@HeckeWeil.Money.payRight 1024000000 _ _ qq62 qq21 (@HeckeWeil.Money.payLeft 1024000000 _ qq63 qq65 qq21 (@HeckeWeil.Money.payLeaf 0 1024000000 qq21)))
                     let qq77 := HeckeWeil.Money.scale 2048000000 qq44
                     let qq78 := qq72 + (qq77 + qq56)
                     let qq79 := qq54 + qq78
                     let qq80 := qq51 + qq79
                     have qq81 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq21 + qq65) _ (@HeckeWeil.Money.payRight 1024000000 _ qq61 qq60 qq41 (@HeckeWeil.Money.payLeaf 0 1024000000 qq41))
                     have qq82 := HeckeWeil.Money.payRight _ _ _ qq80 _ (HeckeWeil.Money.payLeft _ _ _ qq69 _ qq81)
                     have qq84 := HeckeWeil.Money.payLeaf 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                     have qq85 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq84
                     have qq86 := HeckeWeil.Money.payLeft _ _ _ qq79 _ (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq85)
                     let qq87 := qq60 + HeckeWeil.Money.scale 0 qq41
                     let qq88 := qq87 + (HeckeWeil.Money.scale 0 qq21 + qq65)
                     let qq89 := qq88 + qq69
                     let qq90 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq50 + qq79
                     let qq91 := qq90 + qq89
                     have qq92 := HeckeWeil.Money.payScale 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq91 (qq80 + qq89) 1 (HeckeWeil.Money.payLeft _ _ _ qq89 _ qq86)
                     have qq93 := HeckeWeil.Money.payLeaf 40960000 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                     have qq94 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1) _ qq93
                     have qq95 := HeckeWeil.Money.payLeft _ _ _ qq79 _ (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq94)
                     have qq96 := HeckeWeil.Money.payScale 40960000 1 qq91
                       (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 81920000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq50 + qq79 + qq89)
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq89 _ qq95)
                     have qq98 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                     have qq99 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq98
                     have qq100 := HeckeWeil.Money.payRight _ _ _ qq88 _ (HeckeWeil.Money.payRight _ _ _ qq68 _ qq99)
                     have qq102 := HeckeWeil.Money.payLeaf 81920000 81920000 (Real.log 1)
                     have qq103 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq48 _ qq102)
                     have qq104 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq103
                     have qq105 := HeckeWeil.Money.payLeft _ _ _ (qq88 + (qq68 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ qq79 _ qq104)
                     have qq109 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                     have qq110 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq109
                     have qq111 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq110
                     have qq112 := HeckeWeil.Money.payRight _ _ _ qq88 _ (HeckeWeil.Money.payRight _ _ _ qq68 _ qq111)
                     let qq113 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 163840000 (Real.log 1) + qq48))
                     let qq114 := qq113 + qq79
                     let qq115 := qq88 + (qq68 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                     have qq116 := HeckeWeil.Money.payScale 40960000 1 (qq114 + qq115) (qq114 + (qq88 + (qq68 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq114 _ qq112)
                     have qq117 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                     have qq118 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq117
                     have qq119 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq118
                     have qq120 := HeckeWeil.Money.payRight _ _ _ qq88 _ (HeckeWeil.Money.payRight _ _ _ qq68 _ qq119)
                     have qq121 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq116 (HeckeWeil.Money.payRight _ _ _ qq114 _ qq120)
                     have qq122 := HeckeWeil.Money.payRight _ _ _ qq113 _ (@HeckeWeil.Money.payLeft 40960000 qq54 _ qq78 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq53 _ (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
                     let qq124 := qq53 + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                     let qq125 := qq124 + qq78
                     have qq126 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                     let qq127 := HeckeWeil.Money.scale 122880000 (Real.log 1) + qq48
                     have qq128 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq127 _ qq126)
                     have qq129 := HeckeWeil.Money.payLeft _ _ _ qq115 _ (HeckeWeil.Money.payLeft _ _ _ qq125 _ qq128)
                     let qq130 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq127)
                     let qq131 := qq130 + qq125
                     have qq132 := HeckeWeil.Money.payScale 40960000 2 (qq131 + qq115)
                       (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq127) + qq125 + qq115) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq129
                     have qq133 := HeckeWeil.Money.payLeaf 122880000 40960000 (Real.log 1)
                     have qq134 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq48 _ qq133)
                     have qq135 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq134
                     have qq136 := HeckeWeil.Money.payLeft _ _ _ qq115 _ (HeckeWeil.Money.payLeft _ _ _ qq125 _ qq135)
                     have qq137 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq117
                     have qq138 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq137
                     have qq139 := HeckeWeil.Money.payRight _ _ _ qq88 _ (HeckeWeil.Money.payRight _ _ _ qq68 _ qq138)
                     have qq141 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 1024000000 qq20)
                     have qq142 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq21) _ qq141
                     let qq143 := qq68 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                     have qq144 := HeckeWeil.Money.payLeft _ _ _ qq143 _ (HeckeWeil.Money.payRight _ _ _ qq87 _ qq142)
                     let qq145 := HeckeWeil.Money.scale 0 qq20
                     have qq146 := HeckeWeil.Money.payLeft _ _ _ (qq145 + HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 1024000000 qq21)
                     have qq147 := HeckeWeil.Money.payLeft _ _ _ qq143 _ (HeckeWeil.Money.payRight _ _ _ qq87 _ qq146)
                     have qq148 := HeckeWeil.Money.payRight _ _ _ qq124 _ (@HeckeWeil.Money.payRight 1024000000 _ _ qq72 qq22 (@HeckeWeil.Money.payRight 1024000000 qq56 _ qq77 qq22 (@HeckeWeil.Money.payLeaf 1024000000 1024000000 qq22)))
                     let qq149 := qq63 + (qq145 + HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                     let qq150 := qq87 + qq149 + qq143
                     have qq151 := HeckeWeil.Money.payLeft _ _ _ qq150 _ (HeckeWeil.Money.payRight _ _ _ qq130 _ qq148)
                     have qq152 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq131 _ qq147) qq151
                     let qq154 := qq77 + HeckeWeil.Money.scale 2048000000 qq22
                     have qq155 := HeckeWeil.Money.payRight _ _ _ qq124 _ (HeckeWeil.Money.payLeft _ _ _ qq154 _ qq55)
                     have qq156 := HeckeWeil.Money.payLeft _ _ _ qq150 _ (HeckeWeil.Money.payRight _ _ _ qq130 _ qq155)
                     let qq157 := HeckeWeil.Money.scale 1024000000 qq45
                     let qq158 := qq157 + qq154
                     let qq159 := qq130 + (qq124 + qq158) + qq150
                     have qq160 := HeckeWeil.Money.payScale 102400000 10 qq159 (qq130 + (qq124 + (qq72 + qq154)) + qq150) qq45 qq156
                     have qq161 := HeckeWeil.Money.payRight _ _ _ qq130 _ (@HeckeWeil.Money.payLeft 102400000 qq124 _ qq158 qq52 (@HeckeWeil.Money.payLeft 102400000 qq53 _ _ qq52 (@HeckeWeil.Money.payLeaf 143360000 102400000 qq52)))
                     let qq162 := qq130 + (HeckeWeil.Money.scale 245760000 qq52 + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq158) + qq150
                     have qq163 := HeckeWeil.Money.payScale 102400000 1 qq159 qq162 qq52 (HeckeWeil.Money.payLeft _ _ _ qq150 _ qq161)
                     have qq165 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 102400000 143360000 qq52)
                     have qq166 := HeckeWeil.Money.payRight _ _ _ qq130 _ (HeckeWeil.Money.payLeft _ _ _ qq158 _ qq165)
                     let qq167 := HeckeWeil.Money.scale 102400000 qq52 + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq158
                     let qq168 := qq130 + qq167
                     let qq169 := qq168 + qq150
                     have qq170 := HeckeWeil.Money.payScale 20480000 7 qq169 qq162 qq52 (HeckeWeil.Money.payLeft _ _ _ qq150 _ qq166)
                     have qq171 := HeckeWeil.Money.payLeft _ _ _ qq149 _ (@HeckeWeil.Money.payRight 1024000000 _ qq61 qq60 qq41 (@HeckeWeil.Money.payLeaf 0 1024000000 qq41))
                     have qq172 := HeckeWeil.Money.payRight _ _ _ qq168 _ (HeckeWeil.Money.payLeft _ _ _ qq143 _ qq171)
                     let qq173 := qq62 + qq149 + qq143
                     have qq174 := HeckeWeil.Money.payScale 20480000 50 qq169 (qq168 + qq173) qq41 qq172
                     let qq178 := HeckeWeil.Money.scale 122880000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log qq5)
                     let qq179 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq178
                     let qq180 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq179
                     have qq181 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                     have qq182 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 102400000 qq52) _ qq181
                     have qq183 := HeckeWeil.Money.payRight _ _ _ qq180 _ (HeckeWeil.Money.payLeft _ _ _ qq158 _ qq182)
                     have qq184 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log qq5)
                     have qq185 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ qq184
                     have qq186 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq185
                     have qq187 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq186
                     have qq188 := HeckeWeil.Money.payLeft _ _ _ qq173 _ (HeckeWeil.Money.payLeft _ _ _ qq167 _ qq187)
                     have qq189 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq173 _ qq183) qq188
                     have qq190 := HeckeWeil.Money.payRight _ _ _ qq180 _ (@HeckeWeil.Money.payLeft 40960000 _ qq54 qq158 qq52 (@HeckeWeil.Money.payLeft 40960000 _ qq53 _ qq52 (@HeckeWeil.Money.payLeaf 102400000 40960000 qq52)))
                     have qq197 := fun (qq191 : 0 < qq15) (qq192 : 0 < HeckeWeil.Money.NormLemma.qp 6 49) (qq193 : 0 ≤ qq6) => have qq196 := (fun (qq194 : qq6 ≤ 0) => have qq195 := (HeckeWeil.Money.DB.rpZeroPos _ _ qq192 qq193 qq194 :);
                       (HeckeWeil.Money.absurdLe _ _ qq195 qq191 :) :); (HeckeWeil.Money.refuteLe _ _ qq196 :)
                     have qq201 := HeckeWeil.Money.payRight _ _ _ qq54 _ (@HeckeWeil.Money.payRight 1024000000 _ _ qq157 qq44 (@HeckeWeil.Money.payLeft 1024000000 _ qq77 qq56 qq44 (@HeckeWeil.Money.payLeaf 1024000000 1024000000 qq44)))
                     have qq202 := HeckeWeil.Money.payLeft _ _ _ qq173 _ (HeckeWeil.Money.payRight _ _ _ qq180 _ qq201)
                     have qq203 := HeckeWeil.Money.payRight _ _ _ qq54 _ (@HeckeWeil.Money.payRight 1024000000 _ qq154 qq157 qq22 (@HeckeWeil.Money.payRight 1024000000 qq56 _ qq77 qq22 (@HeckeWeil.Money.payLeaf 1024000000 1024000000 qq22)))
                     have qq204 := HeckeWeil.Money.payLeft _ _ _ qq173 _ (HeckeWeil.Money.payRight _ _ _ qq180 _ qq203)
                     have qq205 := HeckeWeil.Money.payLeft _ _ _ qq143 _ (@HeckeWeil.Money.payLeft 1024000000 qq62 _ qq149 qq59 (@HeckeWeil.Money.payLeft 1024000000 qq60 _ qq61 qq59 (@HeckeWeil.Money.payLeaf 1024000000 1024000000 qq59)))
                     let qq206 := qq54 + (qq157 + (HeckeWeil.Money.scale 1024000000 qq44 + qq56))
                     let qq207 := qq180 + qq206
                     let qq212 := HeckeWeil.Money.scale 2048000000 qq59 + qq61
                     have qq213 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                     have qq214 := HeckeWeil.Money.payRight _ _ _ qq63 _ (HeckeWeil.Money.payRight _ _ _ qq145 _ qq213)
                     have qq215 := HeckeWeil.Money.payLeft _ _ _ (qq67 + HeckeWeil.Money.scale 0 qq27 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ qq212 _ qq214)
                     have qq216 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 40960000 _ _ qq67 qq27 (@HeckeWeil.Money.payLeaf 0 40960000 qq27))
                     have qq217 := HeckeWeil.Money.payRight _ _ _ (qq212 + qq149) _ qq216
                     have qq218 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq207 _ qq215) (HeckeWeil.Money.payRight _ _ _ qq207 _ qq217)
                     let qq219 := qq212 + (qq63 + (qq145 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
                     have qq220 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq27) _ (HeckeWeil.Money.payLeaf 40960000 40960000 qq66)
                     have qq221 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq220
                     have qq222 := HeckeWeil.Money.payRight _ _ _ qq207 _ (HeckeWeil.Money.payRight _ _ _ qq219 _ qq221)
                     have qq225 := HeckeWeil.Money.payLeaf 0 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1
                     have qq226 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq225
                     have qq227 := HeckeWeil.Money.payLeft _ _ _ qq206 _ (HeckeWeil.Money.payLeft _ _ _ qq179 _ qq226)
                     let qq228 := HeckeWeil.Money.scale 81920000 qq66
                     let qq229 := qq228 + HeckeWeil.Money.scale 0 qq27
                     let qq230 := qq219 + (qq229 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                     let qq231 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq179 + qq206 + qq230
                     have qq232 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131853572 6931 qq231 (qq207 + qq230) 1
                       (HeckeWeil.Money.payLeft _ _ _ qq230 _ qq227)
                     have qq233 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                     have qq234 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq178 _ qq233)
                     have qq235 := HeckeWeil.Money.payLeft _ _ _ qq230 _ (HeckeWeil.Money.payLeft _ _ _ qq206 _ qq234)
                     let qq236 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002637071440000
                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq178) + qq206 + qq230
                     have qq237 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131853572 10000 qq231 qq236 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq235
                     have qq239 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318345510000
                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                     have qq240 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq178 _ qq239)
                     have qq241 := HeckeWeil.Money.payLeft _ _ _ qq230 _ (HeckeWeil.Money.payLeft _ _ _ qq206 _ qq240)
                     let qq242 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq178
                     let qq243 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq242 + qq206 + qq230
                     have qq244 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 10000 qq243 qq236 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq241
                     have qq245 := HeckeWeil.Money.payLeaf 0 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1
                     have qq246 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq245
                     have qq247 := HeckeWeil.Money.payLeft _ _ _ qq206 _ (HeckeWeil.Money.payLeft _ _ _ qq242 _ qq246)
                     let qq248 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq242 + qq206 + qq230
                     have qq249 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 6932 qq243 qq248 1 (HeckeWeil.Money.payLeft _ _ _ qq230 _ qq247)
                     have qq253 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 190210000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                     have qq254 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq178 _ qq253)
                     have qq255 := HeckeWeil.Money.payLeft _ _ _ qq230 _ (HeckeWeil.Money.payLeft _ _ _ qq206 _ qq254)
                     let qq256 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq179 + qq206
                     let qq257 := qq256 + qq230
                     have qq258 := HeckeWeil.Money.payScale 10000 19021 qq257 qq248 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq255
                     have qq259 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq109
                     have qq260 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq259
                     have qq261 := HeckeWeil.Money.payRight _ _ _ qq219 _ (HeckeWeil.Money.payRight _ _ _ qq229 _ qq260)
                     have qq262 := HeckeWeil.Money.payScale 10000 4096 qq257 (qq256 + (qq219 + (qq229 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq256 _ qq261)
                     have qq264 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 40960000 _ _ qq228 qq27 (@HeckeWeil.Money.payLeaf 0 40960000 qq27))
                     have qq265 := HeckeWeil.Money.payRight _ _ _ qq256 _ (HeckeWeil.Money.payRight _ _ _ qq219 _ qq264)
                     let qq267 := qq228 + HeckeWeil.Money.scale 40960000 qq27 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                     have qq268 := HeckeWeil.Money.payLeft _ _ _ (qq63 + (qq145 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) _ (@HeckeWeil.Money.payLeft 1024000000 qq60 _ qq61 qq59
                       (@HeckeWeil.Money.payLeaf 1024000000 1024000000 qq59))
                     have qq269 := HeckeWeil.Money.payRight _ _ _ qq256 _ (HeckeWeil.Money.payLeft _ _ _ qq267 _ qq268)
                     have qq270 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 1024000000 qq20)
                     have qq271 := HeckeWeil.Money.payRight _ _ _ qq62 _ (HeckeWeil.Money.payRight _ _ _ qq63 _ qq270)
                     have qq272 := HeckeWeil.Money.payRight _ _ _ qq256 _ (HeckeWeil.Money.payLeft _ _ _ qq267 _ qq271)
                     let qq275 := qq62 + (qq63 + (qq64 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
                     have qq276 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 qq27) _ (HeckeWeil.Money.payLeaf 40960000 40960000 qq66)
                     have qq277 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq276
                     have qq278 := HeckeWeil.Money.payRight _ _ _ qq256 _ (HeckeWeil.Money.payRight _ _ _ qq275 _ qq277)
                     have qq280 := HeckeWeil.Money.payLeaf 81920000 40960000 (Real.log 1)
                     have qq281 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ qq48 _ qq280)
                     have qq282 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq281
                     let qq283 := qq275 + qq69
                     have qq284 := HeckeWeil.Money.payLeft _ _ _ qq283 _ (HeckeWeil.Money.payLeft _ _ _ qq206 _ qq282)
                     have qq285 := HeckeWeil.Money.payLeft _ _ _ qq283 _ (@HeckeWeil.Money.payLeft 81920000 _ qq51 qq206 _ (@HeckeWeil.Money.payRight 81920000 _ qq50 _ _ (@HeckeWeil.Money.payLeft 81920000 _ _ qq49 _ qq126)))
                     let qq286 := qq51 + qq206
                     have qq287 := HeckeWeil.Money.payScale 40960000 2
                       (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq49) + qq206 + qq283) (qq286 + qq283) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq285
                     have qq288 := HeckeWeil.Money.payLeft _ _ _ qq69 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq62 _ (@HeckeWeil.Money.payRight 40960000 _ qq65 qq63 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq64 _ qq213)))
                     have qq289 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq287 (HeckeWeil.Money.payRight _ _ _ qq286 _ qq288)
                     have qq295 := fun (qq4 : qq7 = qq8 → qq10 = qq11 → 0 < qq6 → qq5 ≤ qq10 → 0 < qq11) (qq12 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
                       (HeckeWeil.Money.NormLemma.qp 1 0))) (qq13 : qq11 ≤ qq5) (qq14 : 0 < qq15) (qq16 : qq20 = qq21 + qq22) (qq23 : 0 < qq18) (qq24 : qq5 ≤ qq10) (qq25 : qq10 = qq11) (qq26 : Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq27) (qq28 : HeckeWeil.Money.scale 19021 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (qq29 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq30 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
                       (HeckeWeil.Money.NormLemma.qp 3 0)) (qq31 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq32 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000
                       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq33 : Real.log 1 = 0) (qq34 : qq37 < qq19) (qq38 : Real.log (Real.exp
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                       (qq39 : HeckeWeil.Money.scale 1
                       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                       (qq40 : qq21 = -qq41) (qq42 : 0 < HeckeWeil.Money.NormLemma.qp 6 49) (qq43 : qq44 = -qq45) (qq46 : qq7 = qq8) => have qq75 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq71 (HeckeWeil.Money.payLeft _ _ _ qq70 _ qq74)
                       (@HeckeWeil.Money.flipEq qq44 _ qq43) :); have qq83 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq80 _ qq76) (HeckeWeil.Money.payNeg _ _ _ _ qq82) (@HeckeWeil.Money.weakenEq qq21 _ qq40) :);
                       have qq97 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq92 qq96 (@HeckeWeil.Money.flipEq _ _ qq39) :); have qq101 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq89 _ qq95)
                       (HeckeWeil.Money.payRight _ _ _ qq90 _ qq100) (@HeckeWeil.Money.flipEq _ _ qq38) :); have qq106 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 81920000 _) qq105 (HeckeWeil.Money.flipEq _ _ qq33) :);
                       have qq107 := (HeckeWeil.Money.stepLL _ _ _ qq97 (HeckeWeil.Money.stepLL _ _ _ qq101 qq106) :); have qq108 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq75 qq83) qq107 :);
                       have qq123 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq121 (HeckeWeil.Money.payLeft _ _ _ qq115 _ qq122) (@HeckeWeil.Money.flipEq _ _ qq30) :); have qq140 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq132 qq136) (HeckeWeil.Money.payRight _ _ _ qq131 _ qq139) (@HeckeWeil.Money.flipEq _ _ qq29) :); have qq153 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                       (HeckeWeil.Money.payRight _ _ _ qq131 _ qq144) qq152 (@HeckeWeil.Money.weakenEq qq20 _ qq16) :); have qq238 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq232 qq237 qq32 :);
                       have qq250 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq244 qq249 qq31 :); have qq263 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq258 qq262 qq28 :); have qq266 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                       (@HeckeWeil.Money.payRight 40960000 _ _ qq256 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq219 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq229 _ qq99))) qq265 qq26 :);
                       have qq290 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq284 qq289 qq12 :); have qq294 := (fun (qq47 : 0 ≤ qq6) => have qq164 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq160 qq163 (@HeckeWeil.Money.weakenEq _ _
                       (@HeckeWeil.Money.DB.rpQ qq6 0 9 qq47)) :); have qq175 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq170 qq174 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpQ qq6 6 49 qq47)) :);
                       have qq176 := (HeckeWeil.Money.stepLL _ _ _ qq153 (HeckeWeil.Money.stepLL _ _ _ qq164 qq175) :); have qq177 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq123 qq140) qq176 :);
                       have qq198 := (HeckeWeil.Money.protectCut _ qq197 qq14 qq42 qq47 :); have qq199 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq198) :); have qq200 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq189
                       (HeckeWeil.Money.payLeft _ _ _ qq173 _ qq190) qq199 :); have qq208 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 9) qq198 :); have qq209 := (HeckeWeil.Money.DB.Same.pos
                       (HeckeWeil.Money.DB.invSame qq35) qq208 :); have qq210 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq209 qq23) :); have qq211 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq202 qq204) (HeckeWeil.Money.payRight _ _ _ qq207 _ qq205) (HeckeWeil.Money.flipEq _ _ qq210) :); have qq223 := (HeckeWeil.Money.DB.mulLogP _ _ (qq4 qq46 qq25 qq198 qq24) :);
                       have qq224 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq218 qq222 (HeckeWeil.Money.flipEq _ _ qq223) :); have qq251 := (HeckeWeil.Money.stepLT _ _ _ qq224 (HeckeWeil.Money.stepTT _ _ _ qq238 qq250) :);
                       have qq252 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq200 qq211) qq251 :); have qq273 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.DB.mulPP _ _ qq209 qq23) qq34 :);
                       have qq274 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq269 qq272 qq273 :); have qq279 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq278 (@HeckeWeil.Money.payLeft 40960000 qq256 _ _ _
                       (@HeckeWeil.Money.payLeft 40960000 _ _ qq206 _ (@HeckeWeil.Money.payRight 40960000 qq179 _ _ _ qq186))) (@HeckeWeil.Money.Bridge.cmpLe _ qq11 qq66 (@HeckeWeil.Money.Bridge.right qq11) _ qq5 _
                       (@HeckeWeil.Money.Bridge.right qq5) (qq4 qq46 qq25 qq198 qq24) qq13) :); have qq291 := (HeckeWeil.Money.stepTL _ _ _ qq274 (HeckeWeil.Money.stepLL _ _ _ qq279 qq290) :); have qq292 := (HeckeWeil.Money.stepLT _ _ _
                       (HeckeWeil.Money.stepLL _ _ _ qq263 qq266) qq291 :); have qq293 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq108 qq177) (HeckeWeil.Money.stepTT _ _ _ qq252 qq292) :);
                       (HeckeWeil.Money.crash _ qq293 :) :); (HeckeWeil.Money.refuteLe _ _ qq294 :)
                     let qq301 := HeckeWeil.Money.scale 0 qq6
                     let qq302 := HeckeWeil.Money.scale 100 qq11 + HeckeWeil.Money.scale 100 qq10
                     let qq303 := qq8 + qq301 + qq302
                     have qq304 := HeckeWeil.Money.payScale 1 1 qq303 (qq8 + qq7 + qq302) qq6 (@HeckeWeil.Money.payLeft 1 _ _ _ qq6 (@HeckeWeil.Money.payRight 1 _ qq7 qq8 qq6 (@HeckeWeil.Money.payLeaf 0 1 qq6)))
                     have qq305 := HeckeWeil.Money.payScale 1 100 qq303 (HeckeWeil.Money.scale 200 qq5 + qq301 + qq302) qq5 (@HeckeWeil.Money.payLeft 100 _ _ qq302 qq5 (@HeckeWeil.Money.payLeft 100 qq8 _ qq301 qq5
                       (@HeckeWeil.Money.payLeaf 100 100 qq5)))
                     have qq307 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq11) _ (HeckeWeil.Money.payLeaf 0 100 qq10)
                     have qq308 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq5 + qq301) _ qq307
                     have qq309 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq10) _ (HeckeWeil.Money.payLeaf 100 100 qq11)
                     have qq310 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq5 + qq301) _ qq309
                     have qq312 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 qq5 + qq301 + (HeckeWeil.Money.scale 200 qq11 + HeckeWeil.Money.scale 0 qq10))
                     have qq313 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq5) _ (HeckeWeil.Money.payLeaf 0 1 qq6)
                     have qq314 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 qq11 + HeckeWeil.Money.scale 0 qq10) _ qq313
                     have qq320 := fun (qq296 : qq7 = qq8) (qq297 : qq10 = qq11) (qq298 : 0 < qq6) (qq299 : qq5 ≤ qq10) => have qq306 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq304 qq305 (HeckeWeil.Money.weakenEq _ _ qq296) :);
                       have qq311 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq308 qq310 (HeckeWeil.Money.weakenEq _ _ qq297) :); have qq315 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq312 qq314 qq298 :);
                       have qq316 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ qq5 (@HeckeWeil.Money.payLeft 100 qq8 _ qq7 qq5 (@HeckeWeil.Money.payLeaf 100 100 qq5)))
                       (@HeckeWeil.Money.payRight 100 _ qq302 _ qq10 qq307) qq299 :); have qq319 := (fun (qq300 : qq11 ≤ 0) => have qq317 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ qq11 _
                       (@HeckeWeil.Money.payRight 100 _ _ _ qq11 qq309) (@HeckeWeil.Money.payZero 100 _) qq300) qq316 :); have qq318 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq306 qq311)
                       (HeckeWeil.Money.stepTL _ _ _ qq315 qq317) :); (HeckeWeil.Money.crash _ qq318 :) :); (HeckeWeil.Money.refuteLe _ _ qq319 :)
                     have qq321 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                     have qq327 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                     have qq331 := fun (qq322 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq323 : HeckeWeil.Money.scale 10000 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq325 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
                       (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq322 :);
                       have qq326 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _)))
                       (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq323 :); have qq330 := (fun (qq324 : HeckeWeil.Money.scale 4 (Real.log
                       (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq328 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                       (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq327 qq324 :); have qq329 := (HeckeWeil.Money.stepTT _ _ _ qq325 (HeckeWeil.Money.stepTT _ _ _ qq326 qq328) :); (HeckeWeil.Money.crash _ qq329 :) :);
                       (HeckeWeil.Money.refuteLt _ _ qq330 :)
                     have qq332 := HeckeWeil.Money.protectCut _ qq331 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                     have qq333 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                       (HeckeWeil.Money.Bridge.dyadic _ _ _ qq321 2) HeckeWeil.Money.DB.onePos qq332
                     have qq337 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq10) _ (HeckeWeil.Money.payLeaf 0 1 qq11)
                     have qq338 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq5) _ qq337
                     have qq339 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq11) _ (HeckeWeil.Money.payLeaf 1 1 qq10)
                     have qq340 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq5) _ qq339
                     have qq345 := fun (qq334 : qq10 = qq11) (qq335 : qq10 ≤ qq5) => have qq341 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq338 qq340 (HeckeWeil.Money.flipEq _ _ qq334) :); have qq344 := (fun (qq336 : qq5 < qq11) =>
                       have qq342 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq10 qq5 qq340 (@HeckeWeil.Money.payLeft 1 _ _ _ qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5)) qq335) (@HeckeWeil.Money.payLt 0 _ _ _ qq5 qq11
                       (@HeckeWeil.Money.payLeft 1 _ _ _ qq5 (@HeckeWeil.Money.payLeaf 1 1 qq5)) qq338 qq336) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq341 qq342) :) :); (HeckeWeil.Money.refuteLt _ _ qq344 :)
                     have qq346 := HeckeWeil.Money.NormLemma.ticomm qq9 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                     have qq347 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                     have qq348 := HeckeWeil.Money.DB.rpPos _ qq9 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                     have qq349 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r qq3))
                     have qq350 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 qq3.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq9 qq9
                       (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr qq9)))
                     have qq351 := HeckeWeil.Money.Translate.n_eq _ _ _ _ qq349 qq350
                     have qq352 := HeckeWeil.Money.Translate.yes _ _ qq351 (Param.r_eq qq3)
                     have qq353 := HeckeWeil.Money.DB.logPosLe _ _ qq348 (HeckeWeil.Money.flipEq _ _ qq352)
                     have qq354 := HeckeWeil.Money.protectCut _ qq345 (HeckeWeil.Money.DB.rpLog _ _ _ qq346 qq347) qq353
                     have qq361 := fun (qq357 : qq6 ≤ 0) => have qq360 := (fun (qq358 : 0 < qq5) => have qq359 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 qq5) qq358 :);
                       (HeckeWeil.Money.absurdLt _ _ qq359 qq357 :) :); (HeckeWeil.Money.refuteLt _ _ qq360 :)
                     have qq364 := fun (qq355 : 0 < qq5) => have qq363 := (fun (qq356 : qq6 ≤ 0) => HeckeWeil.Money.badPair _ _ qq355 (HeckeWeil.Money.protectCut _ qq361 qq356) :); (HeckeWeil.Money.refuteLe _ _ qq363 :)
                     have qq365 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                     have qq366 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                     have qq367 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq366
                     have qq368 := HeckeWeil.Money.NormLemma.tr _ _ _ qq367 (@HeckeWeil.Money.NormLemma.ti1' _)
                     have qq369 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq368
                     have qq370 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq369) (HeckeWeil.Money.NormLemma.rr qq9)
                     have qq371 := HeckeWeil.Money.Translate.yes _ _ qq370 (Param.t_big qq3)
                     have qq372 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq371
                     have qq373 := HeckeWeil.Money.DB.mulPP _ _ (@HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq321 2) HeckeWeil.Money.DB.onePos qq332) qq372
                     have qq374 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right qq11) _ _ _ (HeckeWeil.Money.Bridge.right qq5) qq373 qq354
                     have qq375 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 6 49) (HeckeWeil.Money.protectCut _ qq364 qq374)
                     have qq376 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq15) qq375
                     have qq377 := HeckeWeil.Money.stepTL _ _ _ qq348 (HeckeWeil.Money.flipEq _ _ qq352)
                     have qq378 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r qq3)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100)
                       (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ qq349 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                     have qq379 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq378 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                     have qq380 := HeckeWeil.Money.Translate.yes _ _ qq379 (@And.left _ _ (@ParamV.P_bounds u))
                     have qq381 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq377) qq380
                     have qq382 := HeckeWeil.Money.DB.mulPP _ _ qq381 (scale_pos c.q)
                     have qq383 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq376 qq382)
                     have qq384 := HeckeWeil.Money.DB.logPosLe _ _ qq377 (HeckeWeil.Money.weakenEq _ _ qq352)
                     have qq385 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                     have qq386 := HeckeWeil.Money.NormLemma.ticomm (scale c.q) (ParamV.P u)
                     have qq387 := HeckeWeil.Money.Translate.rdiv (Nat.cast 14) ((10 ^ 2 : ℝ) :)
                     have qq388 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
                     have qq389 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
                     have qq390 := HeckeWeil.Money.NormLemma.tr _ _ _ qq389 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
                     have qq391 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ qq388 qq390)
                     have qq392 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq391) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
                     have qq393 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 13) qq392
                     have qq394 := HeckeWeil.Money.NormLemma.qp_mul 13 0 0 99 6 49 rfl
                     have qq395 := HeckeWeil.Money.NormLemma.tr _ _ _ qq387 (HeckeWeil.Money.NormLemma.tr _ _ _ qq393 qq394)
                     have qq396 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 14 2) qq395
                     have qq397 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq6 (@HeckeWeil.Money.NormLemma.co₂ _ qq5 qq5 _ _ (@HeckeWeil.Money.NormLemma.rr qq5)
                       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq5 _)) qq396
                     have qq398 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq386 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq397)
                     have qq399 := HeckeWeil.Money.NormLemma.tr _ _ _ qq398 (HeckeWeil.Money.NormLemma.ticomm qq18 qq17)
                     have qq400 := HeckeWeil.Money.Translate.rdiv qq2 (@HPow.hPow ℝ ℝ ℝ _ (Param.L qq3) 0.14)
                     have qq401 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ qq2 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (qq5 * 100) 0.14))) _ qq400 qq399
                     have qq402 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 1 : ℝ) :)
                     have qq403 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
                     have qq404 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
                     have qq405 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
                     have qq406 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ qq404 qq405
                     have qq407 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ qq403 qq406)
                     have qq408 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq407) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
                     have qq409 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq408
                     have qq410 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
                     have qq411 := HeckeWeil.Money.NormLemma.tr _ _ _ qq402 (HeckeWeil.Money.NormLemma.tr _ _ _ qq409 qq410)
                     have qq412 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) qq411
                     have qq413 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq6 (@HeckeWeil.Money.NormLemma.co₂ _ qq5 qq5 _ _ (@HeckeWeil.Money.NormLemma.rr qq5)
                       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm qq5 _)) qq412
                     have qq414 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq386 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq413)
                     have qq415 := HeckeWeil.Money.NormLemma.tr _ _ _ qq414 (HeckeWeil.Money.NormLemma.ticomm qq18 qq36)
                     have qq416 := HeckeWeil.Money.Translate.rdiv qq2 (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) 0.1)
                     have qq417 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ qq2 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (qq5 * 100) 0.1))) _ qq416 qq415
                     have qq418 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq401 qq417
                     have qq420 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                     have qq422 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ qq364 qq374)
                     have qq423 := fun (qq1 : @Not (@LE.le ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ qq2 (@HPow.hPow ℝ ℝ ℝ _ (Param.L qq3) 0.14)) (@HDiv.hDiv ℝ ℝ ℝ _ qq2 (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) 0.1)))) => have qq419 := (HeckeWeil.Money.refuteLe _ _
                       (HeckeWeil.Money.Translate.no _ _ qq418 qq1) :); have qq421 := (HeckeWeil.Money.protectCut _ qq295 (HeckeWeil.Money.protectCut _ qq320) qq333 qq354 qq375 qq383 qq382 qq384 (HeckeWeil.Money.DB.rpLog _ _ _ qq346 qq347)
                       (@HeckeWeil.Money.DB.logPosLe _ qq9 (@Real.exp_pos _) qq371) qq385 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
                       (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one qq419 (@Real.log_exp _) qq420 (Real.log_inv qq15) (HeckeWeil.Money.NormLemma.qp_pos 6 49)
                       (Real.log_inv qq35) (HeckeWeil.Money.DB.mulScale 99 0 qq5) :); (HeckeWeil.Money.badPair _ _ qq421 qq422 :)
                     exact Classical.byContradiction qq423)) le_rfl)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2
     let qq1 := c.S.toCabinet
     have qq2 := @Cabinet.sound (ActDataV.script d) qq1
     let qq3 := scale c.q
     let qq4 := qq3 * ParamV.P u
     let qq5 := @HMul.hMul ℝ ℝ ℝ _ qq4 (@HPow.hPow ℝ ℝ ℝ _ (Param.L u.base) 0.02)
     have qq6 := @Board.Eye.iris._proof_1 (ActDataV.script d) qq1.W
     have qq7 := @Board.Eye.iris._proof_4 (ActDataV.script d) qq1.W ((slot c).val) ((P c).toBoard) (day c w) qqi2
     have qq8 := @size_sq_cadd (F (Stage.Obj.Cut (Board.Eye.face (day c w)).obj)) ((instFlagsF (Stage.Obj.Cut (Board.Eye.face (day c w)).obj)).toWBTCone.toAxialCone.toCone) Y (Duo.fst m w)
     have qq9 := @congrArg _ Prop _ _ (fun _a => (day c w).depth * _a ≤ qq5) qq8
     let qq10 := size (Duo.fst m w)
     have qq11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have qq12 := @congrArg _ Prop _ _ (fun _a => (day c w).depth * (size Y ^ 2 + qq10 ^ 2 + 2 * _a) ≤ qq5 :) p
     have qq13 := @congrArg _ Prop _ (ParamV.P u) (fun _a => _a * (size Y ^ 2 + qq10 ^ 2 + 2 * 0) ≤ qq5 :) (@rfl ℝ ((day c w).depth))
     let qq15 : ℝ := Nat.cast (Param.r u.base)
     let qq16 := Real.log qq15
     let qq17 := Real.log qq16
     let qq18 := HeckeWeil.Money.scale 2048000 qq17
     let qq19 := HeckeWeil.Money.NormLemma.qp 99 0 * qq16
     let qq20 := Real.log qq19
     let qq21 := HeckeWeil.Money.scale 2048000 qq20
     let qq22 := qq18 + qq21
     let qq23 := qq19 ^ HeckeWeil.Money.NormLemma.qp 0 49
     let qq24 := Real.log qq23
     let qq25 := HeckeWeil.Money.scale 102400000 qq24
     let qq26 := Real.log qq4
     let qq27 := qq25 + HeckeWeil.Money.scale 102400000 qq26
     let qq28 := HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq27
     let qq29 := qq22 + qq28
     have qq30 := HeckeWeil.Money.payLeaf 141946879999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999553703567012 20480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     let qq31 := Real.log (ParamV.P u)
     let qq32 := HeckeWeil.Money.scale 102400000 qq31
     have qq33 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356193016000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq30)
     let qq34 := Real.log qq3
     let qq35 := qq23 * qq4
     let qq36 := Real.log qq35
     let qq37 := HeckeWeil.Money.scale 102400000 qq36
     let qq38 := HeckeWeil.Money.scale 102400000 qq34 + qq37
     let qq39 := size Y ^ 2
     let qq40 := HeckeWeil.Money.scale 102400000 (Real.log qq39)
     let qq41 := qq10 ^ 2
     let qq42 := qq39 + qq41
     let qq43 := qq42 * ParamV.P u
     let qq44 := Real.log qq43
     let qq45 := HeckeWeil.Money.scale 102400000 qq44
     let qq46 := Real.log qq42
     let qq47 := qq45 + HeckeWeil.Money.scale 102400000 qq46
     let qq48 := qq40 + qq47
     let qq49 := qq38 + qq48
     let qq50 : ℝ := Nat.cast u.base.t
     let qq51 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq50
     let qq52 := Real.log qq51
     let qq53 := Real.log qq50
     let qq54 := HeckeWeil.Money.scale 2048000 qq52 + HeckeWeil.Money.scale 2048000 qq53
     let qq55 := HeckeWeil.Money.scale 2048000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq54
     let qq56 := qq55 + (HeckeWeil.Money.scale 2048000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let qq57 := qq49 + qq56
     have qq58 := HeckeWeil.Money.payLeft _ _ _ qq57 _ (HeckeWeil.Money.payLeft _ _ _ qq29 _ qq33)
     let qq59 := HeckeWeil.Money.scale 141946879999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999553703567012 1 + qq32
     let qq60 := qq59 + (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356193016000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1))) + qq29
     let qq61 := qq60 + qq57
     let qq62 := HeckeWeil.Money.scale 141967359999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999553703567012 1 + qq32
     let qq63 := qq62 + (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356193016000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1))) + qq29
     have qq64 := HeckeWeil.Money.payScale 2048000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq61 (qq63 + qq57) 1 qq58
     have qq65 := HeckeWeil.Money.payLeaf 2048000 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have qq66 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356193016000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)) _ qq65
     have qq67 := HeckeWeil.Money.payLeft _ _ _ qq29 _ (HeckeWeil.Money.payRight _ _ _ qq59 _ qq66)
     have qq68 := HeckeWeil.Money.payScale 2048000 1 qq61 (qq59 + (HeckeWeil.Money.scale 4096000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356193016000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1))) + qq29 + qq57)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq57 _ qq67)
     have qq69 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq64 qq68 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have qq70 := HeckeWeil.Money.payLeaf 2048000 2048000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq71 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq70
     have qq72 := HeckeWeil.Money.payRight _ _ _ qq49 _ (HeckeWeil.Money.payRight _ _ _ qq55 _ qq71)
     have qq73 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq57 _ qq67) (HeckeWeil.Money.payRight _ _ _ qq60 _ qq72) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
     have qq74 := HeckeWeil.Money.payLeaf 4096000 4096000 (Real.log 1)
     have qq75 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356193016000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq74
     have qq76 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq75
     have qq77 := HeckeWeil.Money.payLeft _ _ _ qq29 _ (HeckeWeil.Money.payRight _ _ _ qq59 _ qq76)
     have qq78 := HeckeWeil.Money.payLeft _ _ _ (qq49 + (qq55 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ qq77
     have qq79 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 4096000 _) qq78 (HeckeWeil.Money.flipEq _ _ Real.log_one)
     have qq80 := HeckeWeil.Money.payLeaf 0 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq81 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq80
     have qq82 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq81
     have qq83 := HeckeWeil.Money.payRight _ _ _ qq49 _ (HeckeWeil.Money.payRight _ _ _ qq55 _ qq82)
     let qq84 := qq59 + (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356193016000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 8192000 (Real.log 1)))
     let qq85 := qq84 + qq29
     let qq86 := qq49 + (qq55 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq87 := HeckeWeil.Money.payScale 2048000 2 (qq85 + qq86) (qq85 + (qq49 + (qq55 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ qq85 _ qq83)
     have qq88 := HeckeWeil.Money.payLeaf 0 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have qq89 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq88
     have qq90 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq89
     have qq91 := HeckeWeil.Money.payRight _ _ _ qq49 _ (HeckeWeil.Money.payRight _ _ _ qq55 _ qq90)
     have qq92 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq87 (HeckeWeil.Money.payRight _ _ _ qq85 _ qq91)
     have qq93 := HeckeWeil.Money.payRight _ _ _ qq84 _ (@HeckeWeil.Money.payRight 2048000 qq28 _ qq22 _ (@HeckeWeil.Money.payLeft 2048000 _ _ qq27 _ (@HeckeWeil.Money.payLeaf 2048000 2048000 _)))
     have qq94 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq92 (HeckeWeil.Money.payLeft _ _ _ qq86 _ qq93) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl))
     have qq95 := HeckeWeil.Money.payLeaf 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356188920000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq96 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6144000 (Real.log 1)) _ qq95
     have qq97 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq96
     let qq98 := qq22 + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq27)
     have qq99 := HeckeWeil.Money.payLeft _ _ _ qq98 _ (HeckeWeil.Money.payRight _ _ _ qq59 _ qq97)
     let qq100 := qq59 + (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356188920000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)))
     let qq101 := qq100 + qq98
     have qq102 := HeckeWeil.Money.payScale 2048000 2 (qq101 + qq86) (qq59 + (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356193016000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) + qq98 + qq86) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq86 _ qq99)
     have qq103 := HeckeWeil.Money.payLeaf 6144000 2048000 (Real.log 1)
     have qq104 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356193016000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq103
     have qq105 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq104
     have qq106 := HeckeWeil.Money.payLeft _ _ _ qq98 _ (HeckeWeil.Money.payRight _ _ _ qq59 _ qq105)
     have qq107 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq102 (HeckeWeil.Money.payLeft _ _ _ qq86 _ qq106)
     have qq108 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq88
     have qq109 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq108
     have qq110 := HeckeWeil.Money.payRight _ _ _ qq49 _ (HeckeWeil.Money.payRight _ _ _ qq55 _ qq109)
     have qq111 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq107 (HeckeWeil.Money.payRight _ _ _ qq101 _ qq110) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
     have qq112 := HeckeWeil.Money.stepLL _ _ _ qq79 (HeckeWeil.Money.stepLL _ _ _ qq94 qq111)
     have qq113 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq69 qq73) qq112
     let qq114 := qq55 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     have qq115 := HeckeWeil.Money.payLeft _ _ _ qq114 _ (@HeckeWeil.Money.payLeft 102400000 _ qq38 qq48 qq34 (@HeckeWeil.Money.payLeft 102400000 _ _ qq37 qq34 (@HeckeWeil.Money.payLeaf 0 102400000 qq34)))
     let qq116 := HeckeWeil.Money.scale 141946879999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999553703567012 1 + HeckeWeil.Money.scale 0 qq31 + (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356188920000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)))
     have qq117 := HeckeWeil.Money.payRight _ _ _ (qq116 + qq98) _ qq115
     have qq118 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 141946879999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999553703567012 1) _ (HeckeWeil.Money.payLeaf 0 102400000 qq31)
     have qq119 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356188920000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) _ qq118
     have qq120 := HeckeWeil.Money.payLeft _ _ _ (qq49 + qq114) _ (HeckeWeil.Money.payLeft _ _ _ qq98 _ qq119)
     have qq121 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payRight 102400000 _ _ qq25 qq26 (@HeckeWeil.Money.payLeaf 102400000 102400000 qq26))
     have qq122 := HeckeWeil.Money.payRight _ _ _ qq116 _ (HeckeWeil.Money.payRight _ _ _ qq22 _ qq121)
     let qq123 := HeckeWeil.Money.scale 0 qq34
     let qq124 := qq123 + qq37
     let qq125 := qq124 + qq48
     have qq126 := HeckeWeil.Money.payLeft _ _ _ (qq125 + qq114) _ qq122
     have qq127 := HeckeWeil.Money.DB.rpPos _ qq50 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq128 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq50 qq50
       (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr qq50)))
     have qq129 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq15) qq128
     have qq130 := HeckeWeil.Money.Translate.yes _ _ qq129 (Param.r_eq u.base)
     have qq131 := HeckeWeil.Money.stepTL _ _ _ qq127 (HeckeWeil.Money.flipEq _ _ qq130)
     have qq132 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq15 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
       (@HeckeWeil.Money.NormLemma.co₂ _ qq15 qq15 _ _ (HeckeWeil.Money.NormLemma.rr qq15) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat qq15 99))
     have qq133 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq132 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
     have qq134 := HeckeWeil.Money.Translate.yes _ _ qq133 (@And.left _ _ (@ParamV.P_bounds u))
     have qq135 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq131) qq134
     have qq136 := HeckeWeil.Money.DB.mulPP _ _ (scale_pos c.q) qq135
     have qq137 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq136)
     have qq138 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq117 qq120) qq126 qq137
     have qq139 := HeckeWeil.Money.payLeaf 0 2048000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq140 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 qq52 + HeckeWeil.Money.scale 0 qq53) _ qq139
     have qq141 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq140
     let qq142 := HeckeWeil.Money.scale 204800000 qq26
     let qq143 := qq25 + qq142
     let qq144 := HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq143
     let qq145 := qq22 + qq144
     let qq146 := qq116 + qq145
     have qq147 := HeckeWeil.Money.payRight _ _ _ qq146 _ (HeckeWeil.Money.payRight _ _ _ qq125 _ qq141)
     have qq148 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 qq52) _ (HeckeWeil.Money.payLeaf 0 2048000 qq53)
     have qq149 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq148
     have qq150 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq149
     have qq151 := HeckeWeil.Money.payRight _ _ _ qq146 _ (HeckeWeil.Money.payRight _ _ _ qq125 _ qq150)
     have qq152 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq53) _ (HeckeWeil.Money.payLeaf 2048000 2048000 qq52)
     have qq153 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq152
     have qq154 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq153
     have qq155 := HeckeWeil.Money.payRight _ _ _ qq146 _ (HeckeWeil.Money.payRight _ _ _ qq125 _ qq154)
     have qq156 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq162 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
     have qq166 := fun (qq157 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq158 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq160 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq157 :);
       have qq161 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
       (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq158 :); have qq165 := (fun (qq159 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
       have qq163 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq162 qq159 :);
       have qq164 := (HeckeWeil.Money.stepTT _ _ _ qq160 (HeckeWeil.Money.stepTT _ _ _ qq161 qq163) :); (HeckeWeil.Money.crash _ qq164 :) :); (HeckeWeil.Money.refuteLt _ _ qq165 :)
     have qq167 := HeckeWeil.Money.protectCut _ qq166 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have qq168 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq156 2) HeckeWeil.Money.DB.onePos qq167
     have qq169 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq170 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have qq171 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq170
     have qq172 := HeckeWeil.Money.NormLemma.tr _ _ _ qq171 (@HeckeWeil.Money.NormLemma.ti1' _)
     have qq173 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq172
     have qq174 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq173) (HeckeWeil.Money.NormLemma.rr qq50)
     have qq175 := HeckeWeil.Money.Translate.yes _ _ qq174 (Param.t_big u.base)
     have qq176 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq175
     have qq177 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq168 qq176)
     have qq178 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq147 qq151) qq155 (HeckeWeil.Money.flipEq _ _ qq177)
     have qq179 := HeckeWeil.Money.payLeaf 2048000 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let qq180 := HeckeWeil.Money.scale 0 qq17 + qq21
     have qq181 := HeckeWeil.Money.payRight _ _ _ qq180 _ (HeckeWeil.Money.payLeft _ _ _ qq143 _ qq179)
     let qq182 := HeckeWeil.Money.scale 4096000 qq52
     let qq183 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (qq182 + HeckeWeil.Money.scale 0 qq53)
     let qq184 := qq183 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
       (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let qq185 := qq125 + qq184
     have qq186 := HeckeWeil.Money.payLeft _ _ _ qq185 _ (HeckeWeil.Money.payRight _ _ _ qq116 _ qq181)
     have qq187 := HeckeWeil.Money.payLeft _ _ _ qq144 _ (@HeckeWeil.Money.payLeft 2048000 _ qq18 qq21 qq17 (@HeckeWeil.Money.payLeaf 0 2048000 qq17))
     have qq188 := HeckeWeil.Money.payLeft _ _ _ qq185 _ (HeckeWeil.Money.payRight _ _ _ qq116 _ qq187)
     have qq189 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq17) _ (HeckeWeil.Money.payLeaf 2048000 2048000 qq20)
     have qq190 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq143) _ qq189
     have qq191 := HeckeWeil.Money.payLeft _ _ _ qq185 _ (HeckeWeil.Money.payRight _ _ _ qq116 _ qq190)
     have qq198 := fun (qq194 : qq19 ≤ 0) => have qq197 := (fun (qq195 : 0 < qq16) => have qq196 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 qq16) qq195 :); (HeckeWeil.Money.absurdLt _ _ qq196 qq194 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq197 :)
     have qq201 := fun (qq192 : 0 < qq16) => have qq200 := (fun (qq193 : qq19 ≤ 0) => HeckeWeil.Money.badPair _ _ qq192 (HeckeWeil.Money.protectCut _ qq198 qq193) :); (HeckeWeil.Money.refuteLe _ _ qq200 :)
     let qq203 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq50)
     have qq206 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq203) _ (HeckeWeil.Money.payLeaf 0 1 qq51)
     have qq207 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq16) _ qq206
     have qq208 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq51) _ (HeckeWeil.Money.payLeaf 1 1 qq203)
     have qq209 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq16) _ qq208
     have qq214 := fun (qq202 : qq203 = qq51) (qq204 : qq203 ≤ qq16) => have qq210 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq207 qq209 (HeckeWeil.Money.flipEq _ _ qq202) :); have qq213 := (fun (qq205 : qq16 < qq51) =>
       have qq211 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq203 qq16 qq209 (@HeckeWeil.Money.payLeft 1 _ _ _ qq16 (@HeckeWeil.Money.payLeaf 1 1 qq16)) qq204) (@HeckeWeil.Money.payLt 0 _ _ _ qq16 qq51
       (@HeckeWeil.Money.payLeft 1 _ _ _ qq16 (@HeckeWeil.Money.payLeaf 1 1 qq16)) qq207 qq205) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq210 qq211) :) :); (HeckeWeil.Money.refuteLt _ _ qq213 :)
     have qq215 := HeckeWeil.Money.NormLemma.ticomm qq50 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq216 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq217 := HeckeWeil.Money.DB.logPosLe _ _ qq127 (HeckeWeil.Money.flipEq _ _ qq130)
     have qq218 := HeckeWeil.Money.protectCut _ qq214 (HeckeWeil.Money.DB.rpLog _ _ _ qq215 qq216) qq217
     have qq219 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right qq51) _ _ _ (HeckeWeil.Money.Bridge.right qq16) (HeckeWeil.Money.DB.mulPP _ _ qq168 qq176) qq218
     have qq220 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ qq201 qq219)
     have qq221 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq186 qq188) qq191 (HeckeWeil.Money.flipEq _ _ qq220)
     have qq222 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payLeft 102400000 qq25 _ qq142 qq24 (@HeckeWeil.Money.payLeaf 102400000 102400000 qq24))
     have qq223 := HeckeWeil.Money.payRight _ _ _ qq116 _ (HeckeWeil.Money.payRight _ _ _ qq180 _ qq222)
     let qq224 := HeckeWeil.Money.scale 204800000 qq24 + qq142
     have qq225 := HeckeWeil.Money.payScale 2048000 50 (qq116 + (qq180 + (HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq143)) + qq185) (qq116 + (qq180 + (HeckeWeil.Money.scale 2048000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 99 0)) + qq224)) + qq185) qq24 (HeckeWeil.Money.payLeft _ _ _ qq185 _ qq223)
     have qq226 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2048000 1 _ _ qq20 qq191) qq225 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpQ qq19 0 49 (@HeckeWeil.Money.relax _ qq19
       (HeckeWeil.Money.protectCut _ qq201 qq219))))
     have qq227 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 102400000 qq26) _ (HeckeWeil.Money.payLeaf 102400000 102400000 qq24)
     have qq228 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq227
     have qq229 := HeckeWeil.Money.payRight _ _ _ qq116 _ (HeckeWeil.Money.payRight _ _ _ qq180 _ qq228)
     have qq230 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000 qq24) _ (HeckeWeil.Money.payLeaf 102400000 102400000 qq26)
     have qq231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq230
     have qq232 := HeckeWeil.Money.payRight _ _ _ qq116 _ (HeckeWeil.Money.payRight _ _ _ qq180 _ qq231)
     have qq233 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq185 _ qq229) (HeckeWeil.Money.payLeft _ _ _ qq185 _ qq232)
     have qq234 := HeckeWeil.Money.payLeft _ _ _ qq184 _ (@HeckeWeil.Money.payLeft 102400000 qq124 _ qq48 qq36 (@HeckeWeil.Money.payRight 102400000 qq37 _ qq123 qq36 (@HeckeWeil.Money.payLeaf 102400000 102400000 qq36)))
     let qq235 := qq180 + qq28
     let qq236 := qq116 + qq235
     have qq237 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 49) (HeckeWeil.Money.protectCut _ qq201 qq219)
     have qq238 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq237 qq136)
     have qq239 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq233 (HeckeWeil.Money.payRight _ _ _ qq236 _ qq234) (HeckeWeil.Money.flipEq _ _ qq238)
     have qq240 := HeckeWeil.Money.stepLL _ _ _ qq221 (HeckeWeil.Money.stepLL _ _ _ qq226 qq239)
     have qq241 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq138 qq178) qq240
     let qq242 := qq123 + HeckeWeil.Money.scale 204800000 qq36
     have qq243 := HeckeWeil.Money.payRight _ _ _ qq242 _ (@HeckeWeil.Money.payRight 102400000 _ qq47 qq40 qq44 (@HeckeWeil.Money.payLeft 102400000 _ qq45 _ qq44 (@HeckeWeil.Money.payLeaf 0 102400000 qq44)))
     have qq244 := HeckeWeil.Money.payRight _ _ _ qq236 _ (HeckeWeil.Money.payLeft _ _ _ qq184 _ qq243)
     let qq245 := HeckeWeil.Money.scale 0 qq44
     have qq246 := HeckeWeil.Money.payRight _ _ _ qq245 _ (HeckeWeil.Money.payLeaf 102400000 102400000 qq46)
     have qq247 := HeckeWeil.Money.payRight _ _ _ qq242 _ (HeckeWeil.Money.payRight _ _ _ qq40 _ qq246)
     have qq248 := HeckeWeil.Money.payRight _ _ _ qq236 _ (HeckeWeil.Money.payLeft _ _ _ qq184 _ qq247)
     have qq249 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq248 (@HeckeWeil.Money.payLeft 102400000 qq236 _ _ qq31 (@HeckeWeil.Money.payLeft 102400000 qq116 qq100 qq235 qq31 qq119))
     have qq250 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (size Y)) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have qq251 := HeckeWeil.Money.NormLemma.tr _ _ _ qq250 (HeckeWeil.Money.NormLemma.rpnat (size Y) 1)
     have qq252 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (size Y) 2) qq251
     have qq253 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq10) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have qq254 := HeckeWeil.Money.NormLemma.tr _ _ _ qq253 (HeckeWeil.Money.NormLemma.rpnat qq10 1)
     have qq255 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN qq10 2) qq254
     have qq256 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq252 qq255
     have qq257 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr 0)
     have qq258 := HeckeWeil.Money.NormLemma.ti0 (HeckeWeil.Money.NormLemma.qp 1 0)
     have qq259 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ qq256 (HeckeWeil.Money.NormLemma.tr _ _ _ qq257 qq258)
     have qq260 := HeckeWeil.Money.NormLemma.tr _ _ _ qq259 (HeckeWeil.Money.NormLemma.pl0 qq42)
     have qq261 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) qq260
     have qq262 := HeckeWeil.Money.NormLemma.ticomm (ParamV.P u) qq42
     have qq263 := HeckeWeil.Money.Translate.rdiv (Nat.cast 2) ((10 ^ 2 : ℝ) :)
     have qq264 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have qq265 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
     have qq266 := HeckeWeil.Money.NormLemma.tr _ _ _ qq265 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
     have qq267 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ qq264 qq266)
     have qq268 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq267) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
     have qq269 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) qq268
     have qq270 := HeckeWeil.Money.NormLemma.qp_mul 1 0 0 99 0 49 rfl
     have qq271 := HeckeWeil.Money.NormLemma.tr _ _ _ qq263 (HeckeWeil.Money.NormLemma.tr _ _ _ qq269 qq270)
     have qq272 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 2 2) qq271
     have qq273 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq19 (@HeckeWeil.Money.NormLemma.co₂ _ qq16 qq16 _ _ (@HeckeWeil.Money.NormLemma.rr qq16) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm qq16 _)) qq272
     have qq274 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq273
     have qq275 := HeckeWeil.Money.NormLemma.tr _ _ _ qq274 (HeckeWeil.Money.NormLemma.ticomm qq4 qq23)
     have qq276 := HeckeWeil.Money.Translate.r_le _ qq5 _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq261 qq262) qq275
     have qq281 := HeckeWeil.Money.payLeaf 0 141946879999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999553703567012 1
     have qq282 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356188920000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq281)
     let qq283 := HeckeWeil.Money.scale 204800000 qq46
     let qq284 := qq40 + (qq245 + qq283)
     let qq285 := qq242 + qq284
     let qq286 := qq285 + qq184
     have qq287 := HeckeWeil.Money.payLeft _ _ _ qq286 _ (HeckeWeil.Money.payLeft _ _ _ qq235 _ qq282)
     let qq288 := HeckeWeil.Money.scale 0 1 + qq32
     let qq289 := qq288 + (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356188920000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) + qq235 + qq286
     let qq290 := qq100 + qq235
     have qq291 := HeckeWeil.Money.payScale 20479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999935608652 6931 qq289 (qq290 + qq286) 1 qq287
     have qq292 := HeckeWeil.Money.payLeaf 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356188920000 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356086520000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq293 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6144000 (Real.log 1)) _ qq292
     have qq294 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq293
     have qq295 := HeckeWeil.Money.payLeft _ _ _ qq235 _ (HeckeWeil.Money.payRight _ _ _ qq288 _ qq294)
     let qq296 := qq288 + (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998712275440000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) + qq235 + qq286
     have qq297 := HeckeWeil.Money.payScale 20479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999935608652 10000 qq289 qq296 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ qq286 _ qq295)
     have qq298 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq291 qq297 HeckeWeil.Money.LogConst.lower
     have qq299 := HeckeWeil.Money.payLeaf 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356096030000 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356179410000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq300 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6144000 (Real.log 1)) _ qq299
     have qq301 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq300
     have qq302 := HeckeWeil.Money.payLeft _ _ _ qq235 _ (HeckeWeil.Money.payRight _ _ _ qq288 _ qq301)
     let qq303 := qq288 + (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356096030000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) + qq235 + qq286
     have qq304 := HeckeWeil.Money.payScale 20479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999935617941 10000 qq303 qq296 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ qq286 _ qq302)
     have qq305 := HeckeWeil.Money.payLeaf 0 141967359999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999553703567012 1
     have qq306 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356096030000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ qq32 _ qq305)
     have qq307 := HeckeWeil.Money.payLeft _ _ _ qq286 _ (HeckeWeil.Money.payLeft _ _ _ qq235 _ qq306)
     let qq308 := qq62 + (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356096030000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) + qq235 + qq286
     have qq309 := HeckeWeil.Money.payScale 20479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999935617941 6932 qq303 qq308 1 qq307
     have qq310 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq304 qq309 HeckeWeil.Money.LogConst.upper
     have qq311 := HeckeWeil.Money.payLeaf 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356086520000 9510000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq312 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6144000 (Real.log 1)) _ qq311
     have qq313 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq312
     have qq314 := HeckeWeil.Money.payLeft _ _ _ qq235 _ (HeckeWeil.Money.payRight _ _ _ qq62 _ qq313)
     let qq315 := qq62 + (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356086520000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1)))
     let qq316 := qq315 + qq235
     let qq317 := qq316 + qq286
     have qq318 := HeckeWeil.Money.payScale 1000 9510 qq317 qq308 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq286 _ qq314)
     have qq319 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq80
     have qq320 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq319
     have qq321 := HeckeWeil.Money.payRight _ _ _ qq285 _ (HeckeWeil.Money.payRight _ _ _ qq183 _ qq320)
     have qq322 := HeckeWeil.Money.payScale 1000 4096 qq317 (qq316 + (qq285 + (qq183 + (HeckeWeil.Money.scale 4096000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ qq316 _ qq321)
     have qq323 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
     have qq324 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq318 qq322 qq323
     have qq325 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 2048000 _ _ qq182 qq53 (HeckeWeil.Money.payLeaf 0 2048000 qq53))
     have qq326 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq325
     have qq327 := HeckeWeil.Money.payRight _ _ _ qq316 _ (HeckeWeil.Money.payRight _ _ _ qq285 _ qq326)
     have qq328 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2048000 _ _ qq316 _ (@HeckeWeil.Money.payRight 2048000 _ _ qq285 _ (@HeckeWeil.Money.payRight 2048000 _ _ qq183 _ qq71))) qq327
       (@HeckeWeil.Money.DB.logPosLe _ qq50 (@Real.exp_pos _) qq175)
     have qq329 := HeckeWeil.Money.stepTL _ _ _ qq310 (HeckeWeil.Money.stepLL _ _ _ qq324 qq328)
     have qq331 := HeckeWeil.Money.payLeaf 4096000 2048000 (Real.log 1)
     have qq332 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356086520000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq331
     have qq333 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq332
     have qq334 := HeckeWeil.Money.payLeft _ _ _ qq235 _ (HeckeWeil.Money.payRight _ _ _ qq62 _ qq333)
     let qq335 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (qq182 + HeckeWeil.Money.scale 2048000 qq53) + (HeckeWeil.Money.scale 2048000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let qq336 := qq285 + qq335
     have qq337 := HeckeWeil.Money.payLeaf 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356086520000 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq338 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log 1)) _ qq337
     have qq339 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq338
     have qq340 := HeckeWeil.Money.payLeft _ _ _ qq235 _ (HeckeWeil.Money.payRight _ _ _ qq62 _ qq339)
     let qq341 := qq62 + (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356090616000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1)))
     let qq342 := qq341 + qq235
     have qq343 := HeckeWeil.Money.payScale 2048000 2 (qq62 + (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356086520000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1))) + qq235 + qq336) (qq342 + qq336) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq336 _ qq340)
     have qq344 := HeckeWeil.Money.payRight _ _ _ qq342 _ (@HeckeWeil.Money.payRight 2048000 qq335 _ qq285 _ (@HeckeWeil.Money.payLeft 2048000 _ _ _ _ (@HeckeWeil.Money.payLeft 2048000 _ _ _ _ qq139)))
     have qq345 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq336 _ qq334) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq343 qq344) (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _
       (HeckeWeil.Money.Bridge.dyadic _ _ _ qq156 2) HeckeWeil.Money.DB.onePos qq167)
     have qq346 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 qq53) _ (HeckeWeil.Money.payLeaf 2048000 2048000 qq52)
     have qq347 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq346
     have qq348 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq347
     have qq349 := HeckeWeil.Money.payRight _ _ _ qq342 _ (HeckeWeil.Money.payRight _ _ _ qq285 _ qq348)
     have qq350 := HeckeWeil.Money.payLeft _ _ _ qq28 _ (@HeckeWeil.Money.payLeft 2048000 _ qq18 qq21 qq17 (@HeckeWeil.Money.payLeaf 0 2048000 qq17))
     have qq351 := HeckeWeil.Money.payLeft _ _ _ (qq285 + qq56) _ (HeckeWeil.Money.payRight _ _ _ qq341 _ qq350)
     have qq352 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq349 qq351 (@HeckeWeil.Money.Bridge.cmpLe _ qq51 qq52 (HeckeWeil.Money.Bridge.right qq51) _ qq16 qq17 (HeckeWeil.Money.Bridge.right qq16)
       (HeckeWeil.Money.DB.mulPP _ _ qq168 qq176) qq218)
     have qq353 := HeckeWeil.Money.payLeft _ _ _ qq284 _ (@HeckeWeil.Money.payRight 102400000 qq37 _ qq123 qq36 (@HeckeWeil.Money.payLeaf 102400000 102400000 qq36))
     let qq354 := qq341 + qq29
     have qq355 := HeckeWeil.Money.payRight _ _ _ qq354 _ (HeckeWeil.Money.payLeft _ _ _ qq56 _ qq353)
     have qq356 := HeckeWeil.Money.payRight _ _ _ qq124 _ (@HeckeWeil.Money.payRight 102400000 _ _ qq40 qq44 (@HeckeWeil.Money.payLeft 102400000 qq245 qq45 qq283 qq44 (@HeckeWeil.Money.payLeaf 0 102400000 qq44)))
     have qq357 := HeckeWeil.Money.payRight _ _ _ qq354 _ (HeckeWeil.Money.payLeft _ _ _ qq56 _ qq356)
     have qq360 := HeckeWeil.Money.payLeaf 0 102400000 (Real.log qq39)
     have qq361 := HeckeWeil.Money.payLeft _ _ _ (qq45 + qq283) _ qq360
     have qq362 := HeckeWeil.Money.payLeft _ _ _ qq56 _ (HeckeWeil.Money.payRight _ _ _ qq124 _ qq361)
     have qq363 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log qq39) + (qq45 + qq283)) _ (@HeckeWeil.Money.payLeft 102400000 qq123 _ qq37 qq34 (@HeckeWeil.Money.payLeaf 0 102400000 qq34))
     have qq364 := HeckeWeil.Money.payRight _ _ _ qq354 _ (HeckeWeil.Money.payLeft _ _ _ qq56 _ qq363)
     let qq369 := HeckeWeil.Money.scale 0 qq42
     have qq370 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq41 + qq369) _ (HeckeWeil.Money.payLeaf 1 1 qq39)
     have qq371 := HeckeWeil.Money.payLeft _ _ _ qq369 _ (HeckeWeil.Money.payLeaf 1 1 qq41)
     let qq372 := HeckeWeil.Money.scale 2 qq39
     have qq373 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq370 (HeckeWeil.Money.payRight _ _ _ qq372 _ qq371)
     let qq375 := HeckeWeil.Money.scale 2 qq41
     have qq376 := HeckeWeil.Money.payZero 1 (qq372 + (qq375 + qq369))
     have qq377 := HeckeWeil.Money.payRight _ _ _ qq372 _ (@HeckeWeil.Money.payRight 1 qq369 _ qq375 qq42 (@HeckeWeil.Money.payLeaf 0 1 qq42))
     have qq379 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq42) _ (HeckeWeil.Money.payLeaf 1 1 qq41)
     have qq380 := HeckeWeil.Money.payZero 1 (qq372 + (HeckeWeil.Money.scale 1 qq41 + HeckeWeil.Money.scale 1 qq42))
     have qq382 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq41 + HeckeWeil.Money.scale 1 qq42) _ (HeckeWeil.Money.payLeaf 1 1 qq39)
     have qq383 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 1 qq39 + (HeckeWeil.Money.scale 1 qq41 + HeckeWeil.Money.scale 1 qq42))
     have qq387 := fun (qq365 : qq42 = qq42) (qq366 : 0 < qq42) (qq367 : qq41 ≤ 0) => have qq374 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ qq42 (@HeckeWeil.Money.payRight 1 _ _ _ qq42
       (@HeckeWeil.Money.payLeaf 0 1 qq42))) qq373 (HeckeWeil.Money.weakenEq _ _ qq365) :); have qq378 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq376 qq377 qq366 :); have qq381 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ qq372 _ qq379) qq380 qq367 :); have qq386 := (fun (qq368 : qq39 ≤ 0) => have qq384 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq382 qq383 qq368 :); have qq385 := (HeckeWeil.Money.stepTL _ _ _
       (HeckeWeil.Money.stepLT _ _ _ qq374 qq378) (HeckeWeil.Money.stepLL _ _ _ qq381 qq384) :); (HeckeWeil.Money.crash _ qq385 :) :); (HeckeWeil.Money.refuteLe _ _ qq386 :)
     have qq393 := fun (qq388 : 0 < qq43) (qq389 : 0 ≤ ParamV.P u) => have qq392 := (fun (qq390 : qq42 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq390 qq389) qq388 :); (HeckeWeil.Money.refuteLe _ _ qq392 :)
     have qq394 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN qq15 50) qq134
     let qq396 := qq19 ^ HeckeWeil.Money.NormLemma.qp 0 999
     let qq397 := qq396 * qq3
     let qq398 := HeckeWeil.Money.NormLemma.qp 0 9 * qq397
     let qq399 := Real.log qq398
     let qq400 := Real.log qq41
     have qq405 := fun (qq395 : qq399 < qq400) (qq401 : qq41 ≤ qq398) => have qq404 := (fun (qq402 : 0 < qq41) => HeckeWeil.Money.badPair _ _ qq395 (HeckeWeil.Money.DB.logPosLe _ _ qq402 qq401) :); (HeckeWeil.Money.refuteLt _ _ qq404 :)
     let qq407 := Real.log qq397
     let qq408 := Real.log qq396
     let qq409 := qq408 + qq34
     let qq410 := Real.log (HeckeWeil.Money.NormLemma.qp 0 9) + qq407
     let qq411 := qq46 + qq31
     let qq412 := qq34 + qq31
     let qq413 := HeckeWeil.Money.scale 1 qq19
     let qq414 := HeckeWeil.Money.scale 100 qq16
     have qq446 := fun (qq406 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → qq51 ≤ qq16 → qq407 = qq409 → 0 < qq396 → qq399 = qq410 → qq400 ≤ qq399 → qq44 = qq411 → 0 < qq42 → qq26 = qq412 → 0 < qq4 → qq16 ≤ qq203 → qq203 = qq51 → Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq53 → HeckeWeil.Money.scale 9510 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0) → Real.log (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0) → HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log 1 = 0 → qq39 ≤ qq3 → qq35 < qq43 → Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → 0 < HeckeWeil.Money.NormLemma.qp 0 999 → qq42 = qq42 → qq413 = qq414 → qq19 < 0)
       (qq415 : qq399 = qq410) (qq416 : qq44 = qq411) (qq417 : 0 < qq42) (qq418 : qq407 = qq409) (qq419 : 0 < qq396) (qq420 : 0 ≤ qq19) (qq421 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq422 : qq51 ≤ qq16) (qq423 : qq26 = qq412) (qq424 : 0 < qq4) (qq425 : qq16 ≤ qq203) (qq426 : qq203 = qq51) (qq427 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq53) (qq428 : HeckeWeil.Money.scale 9510 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (qq429 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq430 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       (qq431 : Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (qq432 : Real.log
       (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) (qq433 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
       (qq434 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq435 : Real.log 1 = 0) (qq436 : qq39 ≤ qq3) (qq437 : qq35 < qq43) (qq438 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq439 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq440 : 0 < HeckeWeil.Money.NormLemma.qp 0 999) (qq441 : qq42 = qq42) (qq442 : qq413 = qq414) => have qq445 := (fun (qq443 : qq400 ≤ qq399) =>
       have qq444 := (qq406 qq421 qq422 qq418 qq419 qq415 qq443 qq416 qq417 qq423 qq424 qq425 qq426 qq427 qq428 qq429 qq430 qq431 qq432 qq433 qq434 qq435 qq436 qq437 qq438 qq439 qq440 qq441 qq442 :);
       (HeckeWeil.Money.badPair _ _ qq444 qq420 :) :); (HeckeWeil.Money.refuteLe _ _ qq445 :)
     let qq449 := Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq53
     let qq450 := qq24 + qq26
     let qq451 := Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + qq17
     let qq452 := HeckeWeil.Money.scale 1000 qq408
     let qq453 := HeckeWeil.Money.scale 1 qq20
     let qq454 := HeckeWeil.Money.scale 50 qq24
     let qq457 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq400
     have qq490 := HeckeWeil.Money.payRight _ _ _ qq124 _ (@HeckeWeil.Money.payRight 102400000 _ qq47 qq40 qq44 (@HeckeWeil.Money.payLeft 102400000 qq245 qq45 _ qq44 (@HeckeWeil.Money.payLeaf 0 102400000 qq44)))
     have qq491 := HeckeWeil.Money.payRight _ _ _ qq146 _ (HeckeWeil.Money.payLeft _ _ _ qq114 _ qq490)
     have qq492 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 102400000 _ _ qq146 qq46 (@HeckeWeil.Money.payLeft 102400000 _ _ qq114 qq46 (@HeckeWeil.Money.payRight 102400000 _ qq284 qq124 qq46
       (HeckeWeil.Money.payRight _ _ _ qq40 _ qq246)))) (@HeckeWeil.Money.payLeft 102400000 qq146 _ _ qq31 (@HeckeWeil.Money.payLeft 102400000 qq116 qq100 qq145 qq31 qq119))
     have qq495 := HeckeWeil.Money.payRight _ _ _ qq100 _ (@HeckeWeil.Money.payLeft 2048000 _ qq22 qq144 qq20 (@HeckeWeil.Money.payRight 2048000 _ qq21 qq18 qq20 (@HeckeWeil.Money.payLeaf 0 2048000 qq20)))
     let qq496 := qq124 + qq284 + qq114
     let qq497 := HeckeWeil.Money.scale 0 qq20
     let qq498 := qq18 + qq497
     let qq499 := qq100 + (qq498 + qq144) + qq496
     have qq500 := HeckeWeil.Money.payScale 2048000 1 qq499 (qq100 + qq145 + qq496) qq20 (HeckeWeil.Money.payLeft _ _ _ qq496 _ qq495)
     have qq501 := HeckeWeil.Money.payRight _ _ _ qq100 _ (@HeckeWeil.Money.payRight 102400000 qq144 _ qq498 qq24 (@HeckeWeil.Money.payRight 102400000 qq143 qq224 _ qq24 (@HeckeWeil.Money.payLeft 102400000 qq25 _ qq142 qq24
       (HeckeWeil.Money.payLeaf 102400000 102400000 qq24))))
     have qq502 := HeckeWeil.Money.payScale 2048000 50 qq499 (qq100 + (qq498 + (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq224)) + qq496) qq24 (HeckeWeil.Money.payLeft _ _ _ qq496 _ qq501)
     have qq505 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq17 + qq497) _ (HeckeWeil.Money.payLeft _ _ _ qq224 _ qq179)
     have qq506 := HeckeWeil.Money.payLeft _ _ _ qq496 _ (HeckeWeil.Money.payRight _ _ _ qq100 _ qq505)
     have qq507 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq224) _ (@HeckeWeil.Money.payLeft 2048000 _ qq18 qq497 qq17 (@HeckeWeil.Money.payLeaf 0 2048000 qq17))
     have qq508 := HeckeWeil.Money.payLeft _ _ _ qq496 _ (HeckeWeil.Money.payRight _ _ _ qq100 _ qq507)
     have qq509 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq17) _ (HeckeWeil.Money.payLeaf 0 2048000 qq20)
     have qq510 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq224) _ qq509
     have qq511 := HeckeWeil.Money.payLeft _ _ _ qq496 _ (HeckeWeil.Money.payRight _ _ _ qq100 _ qq510)
     have qq518 := fun (qq512 : 0 < qq396) (qq513 : 0 < HeckeWeil.Money.NormLemma.qp 0 999) (qq514 : 0 ≤ qq19) => have qq517 := (fun (qq515 : qq19 ≤ 0) => have qq516 := (HeckeWeil.Money.DB.rpZeroPos _ _ qq513 qq514 qq515 :);
       (HeckeWeil.Money.absurdLe _ _ qq516 qq512 :) :); (HeckeWeil.Money.refuteLe _ _ qq517 :)
     let qq534 := qq124 + (qq40 + (qq45 + qq283))
     have qq535 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq346
     have qq536 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq535
     have qq537 := HeckeWeil.Money.payRight _ _ _ qq316 _ (HeckeWeil.Money.payRight _ _ _ qq534 _ qq536)
     have qq545 := fun (qq540 : qq400 < qq46) (qq541 : 0 < qq42) => have qq544 := (fun (qq542 : qq42 ≤ qq41) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ qq42 qq46 (@HeckeWeil.Money.Bridge.right qq42) _ qq41 qq400
       (@HeckeWeil.Money.Bridge.right qq41) qq541 qq542) qq540 :); (HeckeWeil.Money.refuteLe _ _ qq544 :)
     let qq549 := qq315 + qq29
     let qq550 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq54 + (HeckeWeil.Money.scale 2048000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     have qq551 := HeckeWeil.Money.payLeft _ _ _ qq550 _ (HeckeWeil.Money.payRight _ _ _ qq124 _ qq361)
     have qq552 := HeckeWeil.Money.payRight _ _ _ qq549 _ (@HeckeWeil.Money.payLeft 102400000 _ _ qq550 qq34 qq363)
     have qq554 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log qq39)) _ (@HeckeWeil.Money.payRight 102400000 _ qq283 qq45 qq46 (HeckeWeil.Money.payLeaf 102400000 102400000 qq46))
     have qq555 := HeckeWeil.Money.payLeft _ _ _ qq550 _ (HeckeWeil.Money.payRight _ _ _ qq38 _ qq554)
     have qq556 := HeckeWeil.Money.payLeaf 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356086520000 102400000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq557 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6144000 (Real.log 1)) _ qq556
     have qq558 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq557
     have qq559 := HeckeWeil.Money.payLeft _ _ _ qq29 _ (HeckeWeil.Money.payRight _ _ _ qq62 _ qq558)
     let qq560 := qq38 + (HeckeWeil.Money.scale 0 (Real.log qq39) + qq47)
     let qq561 := qq560 + qq550
     let qq562 := qq62 + (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356188920000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6144000 (Real.log 1))) + qq29
     have qq563 := HeckeWeil.Money.payScale 102400000 1 (qq549 + qq561) (qq562 + qq561) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq561 _ qq559)
     have qq564 := HeckeWeil.Money.payLeft _ _ _ qq550 _ (@HeckeWeil.Money.payRight 102400000 _ qq48 qq38 _ (@HeckeWeil.Money.payLeft 102400000 _ qq40 qq47 _ qq360))
     have qq565 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq563 (HeckeWeil.Money.payRight _ _ _ qq562 _ qq564)
     have qq566 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right qq39) 1
     have qq572 := fun (qq567 : qq457 < qq46) (qq568 : 0 < qq42) => have qq571 := (fun (qq569 : qq42 ≤ qq375) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ qq42 qq46 (HeckeWeil.Money.Bridge.right qq42) _ qq375 qq457
       (@HeckeWeil.Money.Bridge.dyadic _ qq41 qq400 (@HeckeWeil.Money.Bridge.right qq41) 1) qq568 qq569) qq567 :); (HeckeWeil.Money.refuteLe _ _ qq571 :)
     have qq577 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356188920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq331
     have qq578 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq577
     have qq579 := HeckeWeil.Money.payLeft _ _ _ qq29 _ (HeckeWeil.Money.payRight _ _ _ qq62 _ qq578)
     let qq580 := qq49 + qq550
     have qq581 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log 1)) _ qq95
     have qq582 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq581
     have qq583 := HeckeWeil.Money.payLeft _ _ _ qq29 _ (HeckeWeil.Money.payRight _ _ _ qq62 _ qq582)
     have qq584 := HeckeWeil.Money.payScale 2048000 2 (qq62 + (HeckeWeil.Money.scale 2048000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356188920000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 4096000 (Real.log 1))) + qq29 + qq580) (qq63 + qq580) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq580 _ qq583)
     have qq585 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4096000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 2048000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ qq54 _ qq139)
     have qq586 := HeckeWeil.Money.payRight _ _ _ qq63 _ (HeckeWeil.Money.payRight _ _ _ qq49 _ qq585)
     have qq592 := fun (qq447 : qq413 = qq414 → qq203 = qq51 → 0 < qq19 → qq16 ≤ qq203 → 0 < qq51) (qq448 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → qq52 ≤ qq17 → qq52 = qq449 → qq36 < qq44 → qq36 = qq450 → qq20 = qq451 → qq452 = qq453 → qq454 = qq453 → qq407 = qq409 → qq399 = qq410 → qq400 ≤ qq399 → qq44 = qq411 → qq26 = qq412 → Real.log
       (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq53 → HeckeWeil.Money.scale 9510 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0) → Real.log (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0) → HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log 1 = 0 → Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → qq400 < qq46)
       (qq455 : qq42 = qq42 → qq41 < qq42 → 0 < qq39) (qq456 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → qq52 ≤ qq17 → qq52 = qq449 → qq36 < qq44 → qq36 = qq450 → qq20 = qq451 → qq452 = qq453 → qq454 = qq453 → qq407 = qq409 → qq399 = qq410 → qq400 ≤ qq399 → qq44 = qq411 → qq26 = qq412 → Real.log
       (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq53 → HeckeWeil.Money.scale 9510 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0) → Real.log (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0) → HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) → Real.log 1 = 0 → Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → qq457 < qq46)
       (qq458 : qq42 = qq42 → qq375 < qq42 → qq42 ≤ qq372) (qq459 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq460 : qq51 ≤ qq16)
       (qq461 : qq407 = qq409) (qq462 : 0 < qq396) (qq463 : qq399 = qq410) (qq464 : qq400 ≤ qq399) (qq465 : qq44 = qq411) (qq466 : 0 < qq42) (qq467 : qq26 = qq412) (qq468 : 0 < qq4) (qq469 : qq16 ≤ qq203) (qq470 : qq203 = qq51)
       (qq471 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq53) (qq472 : HeckeWeil.Money.scale 9510 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (qq473 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq474 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       (qq475 : Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (qq476 : Real.log
       (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) (qq477 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
       (qq478 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq479 : Real.log 1 = 0) (qq480 : qq39 ≤ qq3) (qq481 : qq35 < qq43) (qq482 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq483 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq484 : 0 < HeckeWeil.Money.NormLemma.qp 0 999) (qq485 : qq42 = qq42) (qq486 : qq413 = qq414) => have qq488 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 4096000 _ _ _ _ _ (@HeckeWeil.Money.payZero 4096000 _) qq78
       (@HeckeWeil.Money.flipEq _ _ qq479)) (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 2048000 _ _ _ _ _ qq92 (HeckeWeil.Money.payLeft _ _ _ qq86 _ qq93) (@HeckeWeil.Money.flipEq _ _ qq474))
       (@HeckeWeil.Money.payLe 2048000 _ _ _ _ _ qq107 (HeckeWeil.Money.payRight _ _ _ qq101 _ qq110) (@HeckeWeil.Money.flipEq _ _ qq473))) :); have qq489 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.stepLL _ _ _
       (@HeckeWeil.Money.payLe 2048000 _ qq61 _ _ _ qq64 qq68 (@HeckeWeil.Money.flipEq _ _ qq483)) (@HeckeWeil.Money.payLe 2048000 _ qq61 _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq57 _ qq67) (HeckeWeil.Money.payRight _ _ _ qq60 _ qq72)
       (@HeckeWeil.Money.flipEq _ _ qq482))) qq488 :); have qq493 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq491 qq492 (HeckeWeil.Money.weakenEq _ _ qq465) :); have qq494 := (HeckeWeil.Money.stepLL _ _ _
       (@HeckeWeil.Money.payLe 102400000 _ _ _ qq412 qq26 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq117 qq120) qq126 (@HeckeWeil.Money.flipEq qq26 qq412 qq467)) qq493 :); have qq530 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq304 qq309 qq477 :);
       have qq531 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2048000 _ _ qq316 _ (@HeckeWeil.Money.payRight 2048000 _ _ qq285 _ (@HeckeWeil.Money.payRight 2048000 _ _ qq183 _ qq71))) qq327 qq471 :);
       have qq532 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1000 qq308 qq317 _ _ _ qq318 qq322 qq472) qq531 :); have qq587 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq580 _ qq579)
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq584 qq586) qq459 :); have qq591 := (fun (qq487 : 0 ≤ qq19) => have qq503 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 49 qq487) :);
       have qq504 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq500 qq502 qq503 :); have qq519 := (HeckeWeil.Money.protectCut _ qq518 qq462 qq484 qq487 :); have qq520 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq519) :);
       have qq521 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq506 qq508) qq511 qq520 :); have qq522 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 49) qq519 :);
       have qq523 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq522 qq468) :); have qq524 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payPlus 102400000 _ _ _ qq24 qq26
       (@HeckeWeil.Money.payLeft 102400000 qq290 _ qq496 qq24 (@HeckeWeil.Money.payRight 102400000 qq235 _ qq100 qq24 (HeckeWeil.Money.payRight _ _ _ qq180 _ qq228))) (@HeckeWeil.Money.payLeft 102400000 _ _ qq496 qq26
       (@HeckeWeil.Money.payRight 102400000 _ _ qq100 qq26 (HeckeWeil.Money.payRight _ _ _ qq180 _ qq231)))) (@HeckeWeil.Money.payRight 102400000 qq496 _ qq290 qq36 (@HeckeWeil.Money.payLeft 102400000 _ qq285 qq114 qq36 qq353))
       (HeckeWeil.Money.flipEq _ _ qq523) :); have qq525 := (HeckeWeil.Money.stepLL _ _ _ qq504 (HeckeWeil.Money.stepLL _ _ _ qq521 qq524) :); have qq526 := (HeckeWeil.Money.stepLL _ _ _ qq489 (HeckeWeil.Money.stepLL _ _ _ qq494 qq525) :);
       have qq527 := (HeckeWeil.Money.DB.mulLogP _ _ (qq447 qq486 qq470 qq519 qq469) :); have qq528 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payPlus 2048000 _ _ _ _ qq53 (@HeckeWeil.Money.payRight 2048000 _ _ qq290 _
       (@HeckeWeil.Money.payRight 2048000 _ _ qq285 _ qq141)) (@HeckeWeil.Money.payRight 2048000 _ _ qq290 qq53 (@HeckeWeil.Money.payRight 2048000 _ qq114 qq285 qq53 qq150))) (@HeckeWeil.Money.payRight 2048000 _ qq286 qq290 qq52
       (@HeckeWeil.Money.payRight 2048000 _ qq184 qq285 qq52 qq154)) (HeckeWeil.Money.flipEq _ _ qq527) :); have qq529 := (HeckeWeil.Money.stepLT _ _ _ qq528
       (@HeckeWeil.Money.payLt 20479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999935608651 _ qq289 qq296 _ _ qq291 qq297 qq478) :); have qq533 := (HeckeWeil.Money.stepTT _ _ _ qq529
       (HeckeWeil.Money.stepTL _ _ _ qq530 qq532) :); have qq538 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq537 (@HeckeWeil.Money.payLeft 2048000 qq316 _ _ qq17 (@HeckeWeil.Money.payRight 2048000 qq235 qq29 qq315 qq17 qq350))
       (@HeckeWeil.Money.Bridge.cmpLe _ qq51 qq52 (HeckeWeil.Money.Bridge.right qq51) _ qq16 qq17 (HeckeWeil.Money.Bridge.right qq16) (qq447 qq486 qq470 qq519 qq469) qq460) :); have qq539 := (HeckeWeil.Money.stepTL _ _ _
       (@HeckeWeil.Money.payLt 102399999 _ _ _ qq36 qq44 (@HeckeWeil.Money.payRight 102400000 _ qq336 qq316 qq36 (@HeckeWeil.Money.payLeft 102400000 _ qq285 qq335 qq36 qq353)) (@HeckeWeil.Money.payRight 102400000 _ _ qq316 qq44
       (@HeckeWeil.Money.payLeft 102400000 _ _ qq335 qq44 qq356)) (@HeckeWeil.Money.DB.logPosLt qq35 qq43 (HeckeWeil.Money.DB.mulPP _ _ qq522 qq468) qq481)) qq538 :); have qq546 := (HeckeWeil.Money.DB.logPosLt _ _
       (HeckeWeil.Money.DB.mulPP _ _ qq522 qq468) qq481 :); have qq547 := (qq448 qq459 (@HeckeWeil.Money.Bridge.cmpLe _ qq51 qq52 (HeckeWeil.Money.Bridge.right qq51) _ qq16 qq17 (HeckeWeil.Money.Bridge.right qq16)
       (qq447 qq486 qq470 qq519 qq469) qq460) qq527 qq546 qq523 (HeckeWeil.Money.DB.mulLogP _ _ qq519) (HeckeWeil.Money.DB.rpQ _ 0 999 qq487)
       (HeckeWeil.Money.DB.rpQ _ 0 49 qq487) qq461 qq463 qq464 qq465 qq467 qq471 qq472 qq473 qq474 qq475 qq476 qq477 qq478 qq479 qq482 qq483 :); have qq548 := (qq455 qq485 (HeckeWeil.Money.protectCut _ qq545 qq547 qq466) :);
       have qq553 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq549 _ qq551) qq552 (HeckeWeil.Money.DB.logPosLe _ _ qq548 qq480) :); have qq573 := (qq456 qq459 (@HeckeWeil.Money.Bridge.cmpLe _ qq51 qq52
       (HeckeWeil.Money.Bridge.right qq51) _ qq16 qq17 (HeckeWeil.Money.Bridge.right qq16) (qq447 qq486 qq470 qq519 qq469) qq460) qq527 qq546 qq523 (HeckeWeil.Money.DB.mulLogP _ _ qq519) (HeckeWeil.Money.DB.rpQ _ 0 999 qq487)
       (HeckeWeil.Money.DB.rpQ _ 0 49 qq487) qq461 qq463 qq464 qq465 qq467 qq471 qq472 qq473 qq474 qq475 qq476 qq477 qq478 qq479 qq482 qq483 :); have qq574 := (qq458 qq485 (HeckeWeil.Money.protectCut _ qq572 qq573 qq466) :);
       have qq575 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq42) _ qq372 _ qq566 qq466 qq574 :); have qq576 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq549 _ qq555) qq565 qq575 :);
       have qq588 := (HeckeWeil.Money.stepLL _ _ _ qq553 (HeckeWeil.Money.stepLL _ _ _ qq576 qq587) :); have qq589 := (HeckeWeil.Money.stepTT _ _ _ qq533 (HeckeWeil.Money.stepTL _ _ _ qq539 qq588) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepLT _ _ _ qq526 qq589) :) :); (HeckeWeil.Money.refuteLe _ _ qq591 :)
     let qq598 := HeckeWeil.Money.scale 0 qq19
     let qq599 := HeckeWeil.Money.scale 100 qq51 + HeckeWeil.Money.scale 100 qq203
     let qq600 := qq414 + qq598 + qq599
     have qq601 := HeckeWeil.Money.payScale 1 1 qq600 (qq414 + qq413 + qq599) qq19 (@HeckeWeil.Money.payLeft 1 _ _ _ qq19 (@HeckeWeil.Money.payRight 1 _ qq413 qq414 qq19 (@HeckeWeil.Money.payLeaf 0 1 qq19)))
     have qq602 := HeckeWeil.Money.payScale 1 100 qq600 (HeckeWeil.Money.scale 200 qq16 + qq598 + qq599) qq16 (@HeckeWeil.Money.payLeft 100 _ _ qq599 qq16 (@HeckeWeil.Money.payLeft 100 qq414 _ qq598 qq16
       (@HeckeWeil.Money.payLeaf 100 100 qq16)))
     have qq604 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq51) _ (HeckeWeil.Money.payLeaf 0 100 qq203)
     have qq605 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq16 + qq598) _ qq604
     have qq606 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq203) _ (HeckeWeil.Money.payLeaf 100 100 qq51)
     have qq607 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq16 + qq598) _ qq606
     have qq609 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 qq16 + qq598 + (HeckeWeil.Money.scale 200 qq51 + HeckeWeil.Money.scale 0 qq203))
     have qq610 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq16) _ (HeckeWeil.Money.payLeaf 0 1 qq19)
     have qq611 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 qq51 + HeckeWeil.Money.scale 0 qq203) _ qq610
     have qq617 := fun (qq593 : qq413 = qq414) (qq594 : qq203 = qq51) (qq595 : 0 < qq19) (qq596 : qq16 ≤ qq203) => have qq603 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq601 qq602 (HeckeWeil.Money.weakenEq _ _ qq593) :);
       have qq608 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq605 qq607 (HeckeWeil.Money.weakenEq _ _ qq594) :); have qq612 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq609 qq611 qq595 :); have qq613 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payLeft 100 _ _ _ qq16 (@HeckeWeil.Money.payLeft 100 qq414 _ qq413 qq16 (@HeckeWeil.Money.payLeaf 100 100 qq16))) (@HeckeWeil.Money.payRight 100 _ qq599 _ qq203 qq604) qq596 :); have qq616 := (fun
       (qq597 : qq51 ≤ 0) => have qq614 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ qq51 _ (@HeckeWeil.Money.payRight 100 _ _ _ qq51 qq606) (@HeckeWeil.Money.payZero 100 _) qq597) qq613 :);
       have qq615 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq603 qq608) (HeckeWeil.Money.stepTL _ _ _ qq612 qq614) :); (HeckeWeil.Money.crash _ qq615 :) :); (HeckeWeil.Money.refuteLe _ _ qq616 :)
     let qq643 := HeckeWeil.Money.scale 40960000 qq20
     let qq644 := HeckeWeil.Money.scale 2048000000 qq24
     let qq645 := qq643 + (HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq644)
     let qq646 := HeckeWeil.Money.scale 2048000000 qq26 + HeckeWeil.Money.scale 2048000000 qq34
     let qq647 := HeckeWeil.Money.scale 2048000000 qq36
     let qq648 := qq647 + HeckeWeil.Money.scale 2048000000 qq400
     let qq649 := qq646 + qq648
     let qq650 := qq645 + qq649
     let qq651 := HeckeWeil.Money.scale 38912000 qq17
     let qq652 := HeckeWeil.Money.scale 2048000000 (Real.log 1) + qq651
     let qq653 := HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048411016904000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq652
     have qq654 := HeckeWeil.Money.payLeaf 2696990720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033553621876348 389120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     let qq655 := HeckeWeil.Money.scale 2048000000 qq31 + HeckeWeil.Money.scale 38912000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have qq656 := HeckeWeil.Money.payLeft _ _ _ qq653 _ (HeckeWeil.Money.payLeft _ _ _ qq655 _ qq654)
     let qq657 := HeckeWeil.Money.scale 2048000000 qq44
     let qq658 := HeckeWeil.Money.scale 2048000000 qq408
     let qq659 := qq657 + (HeckeWeil.Money.scale 2048000000 qq46 + qq658)
     let qq660 := HeckeWeil.Money.scale 2048000000 qq407
     let qq661 := HeckeWeil.Money.scale 2048000000 qq399
     let qq662 := qq660 + (qq661 + HeckeWeil.Money.scale 2048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)))
     let qq663 := qq659 + qq662
     let qq664 := HeckeWeil.Money.scale 38912000 qq52 + HeckeWeil.Money.scale 38912000 qq53
     let qq665 := HeckeWeil.Money.scale 38912000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq664
     let qq666 := qq663 + (qq665 + (HeckeWeil.Money.scale 38912000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 2125824000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq667 := HeckeWeil.Money.payLeft _ _ _ qq666 _ (HeckeWeil.Money.payLeft _ _ _ qq650 _ qq656)
     let qq668 := HeckeWeil.Money.scale 2696990720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033553621876348 1 + qq655
     let qq669 := qq668 + qq653 + qq650
     let qq670 := qq669 + qq666
     let qq671 := HeckeWeil.Money.scale 2697379840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033553621876348 1 + qq655
     let qq672 := qq671 + qq653 + qq650
     have qq673 := HeckeWeil.Money.payScale 38912000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq670 (qq672 + qq666) 1 qq667
     have qq674 := HeckeWeil.Money.payLeaf 38912000 38912000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have qq675 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000000 qq31) _ qq674
     have qq676 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2696990720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033553621876348 1) _ qq675
     have qq677 := HeckeWeil.Money.payLeft _ _ _ qq650 _ (HeckeWeil.Money.payLeft _ _ _ qq653 _ qq676)
     let qq678 := HeckeWeil.Money.scale 2048000000 qq31 + HeckeWeil.Money.scale 77824000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have qq679 := HeckeWeil.Money.payScale 38912000 1 qq670 (HeckeWeil.Money.scale 2696990720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033553621876348 1 + qq678 + qq653 + qq650 + qq666)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq666 _ qq677)
     have qq681 := HeckeWeil.Money.payLeaf 38912000 38912000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq682 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ qq681
     have qq683 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2125824000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq682
     have qq684 := HeckeWeil.Money.payRight _ _ _ qq663 _ (HeckeWeil.Money.payRight _ _ _ qq665 _ qq683)
     have qq686 := HeckeWeil.Money.payLeaf 77824000 1970176000 (Real.log 1)
     have qq687 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048411016904000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq651 _ qq686)
     have qq688 := HeckeWeil.Money.payLeft _ _ _ qq650 _ (HeckeWeil.Money.payRight _ _ _ qq668 _ qq687)
     let qq689 := qq665 + (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 2125824000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let qq690 := qq663 + qq689
     have qq693 := HeckeWeil.Money.payLeaf 0 2048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))
     have qq694 := HeckeWeil.Money.payRight _ _ _ qq660 _ (HeckeWeil.Money.payRight _ _ _ qq661 _ qq693)
     have qq695 := HeckeWeil.Money.payLeft _ _ _ qq689 _ (HeckeWeil.Money.payRight _ _ _ qq659 _ qq694)
     have qq696 := HeckeWeil.Money.payRight _ _ _ (qq668 + (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048411016904000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 77824000 (Real.log 1) + qq651)) + qq650) _ qq695
     have qq697 := HeckeWeil.Money.payLeaf 77824000 2048000000 (Real.log 1)
     have qq698 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048411016904000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq651 _ qq697)
     have qq699 := HeckeWeil.Money.payLeft _ _ _ qq650 _ (HeckeWeil.Money.payRight _ _ _ qq668 _ qq698)
     let qq700 := qq660 + (qq661 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)))
     let qq701 := qq659 + qq700
     let qq702 := qq701 + qq689
     have qq703 := HeckeWeil.Money.payLeaf 0 2048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))
     have qq704 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq703
     have qq705 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2125824000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq704
     have qq706 := HeckeWeil.Money.payRight _ _ _ qq701 _ (HeckeWeil.Money.payRight _ _ _ qq665 _ qq705)
     let qq707 := HeckeWeil.Money.scale 2125824000 (Real.log 1) + qq651
     have qq708 := HeckeWeil.Money.payRight _ _ _ (qq668 + (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048411016904000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + qq707) + qq650) _ qq706
     have qq709 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq702 _ qq699) (HeckeWeil.Money.payNeg _ _ _ _ qq708)
     have qq711 := HeckeWeil.Money.payLeaf 77824000 2048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq712 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq711
     have qq713 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ qq712
     have qq714 := HeckeWeil.Money.payRight _ _ _ qq701 _ (HeckeWeil.Money.payRight _ _ _ qq665 _ qq713)
     let qq715 := qq668 + (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048408968904000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq707)
     let qq716 := qq715 + qq650
     let qq717 := qq701 + (qq665 + (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 2125824000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq718 := HeckeWeil.Money.payScale 2048000000 1 (qq716 + (qq701 + (qq665 + (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 77824000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (qq716 + qq717) (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ qq716 _ qq714)
     have qq719 := HeckeWeil.Money.payLeaf 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048408968904000 2048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq720 := HeckeWeil.Money.payRight _ _ _ qq668 _ (HeckeWeil.Money.payLeft _ _ _ qq707 _ qq719)
     have qq721 := HeckeWeil.Money.payLeft _ _ _ qq717 _ (HeckeWeil.Money.payLeft _ _ _ qq650 _ qq720)
     have qq722 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 77824000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq704
     have qq723 := HeckeWeil.Money.payRight _ _ _ qq701 _ (HeckeWeil.Money.payRight _ _ _ qq665 _ qq722)
     have qq725 := HeckeWeil.Money.payLeaf 0 77824000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq726 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq725
     have qq727 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ qq726
     have qq728 := HeckeWeil.Money.payRight _ _ _ qq701 _ (HeckeWeil.Money.payRight _ _ _ qq665 _ qq727)
     let qq729 := qq701 + (qq665 + (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq730 := HeckeWeil.Money.payScale 38912000 2 (qq716 + qq729) (qq716 + (qq701 + (qq665 + (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 77824000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ qq716 _ qq728)
     have qq731 := HeckeWeil.Money.payLeaf 0 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have qq732 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 77824000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq731
     have qq733 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ qq732
     have qq734 := HeckeWeil.Money.payRight _ _ _ qq701 _ (HeckeWeil.Money.payRight _ _ _ qq665 _ qq733)
     have qq735 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq730 (HeckeWeil.Money.payRight _ _ _ qq716 _ qq734)
     have qq736 := HeckeWeil.Money.payLeaf 38912000 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have qq737 := HeckeWeil.Money.payRight _ _ _ qq643 _ (HeckeWeil.Money.payLeft _ _ _ qq644 _ qq736)
     have qq738 := HeckeWeil.Money.payRight _ _ _ qq715 _ (HeckeWeil.Money.payLeft _ _ _ qq649 _ qq737)
     let qq741 := HeckeWeil.Money.scale 77824000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq644
     let qq742 := qq643 + qq741
     let qq743 := qq742 + qq649
     have qq744 := HeckeWeil.Money.payLeaf 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048408891080000 77824000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let qq745 := HeckeWeil.Money.scale 2086912000 (Real.log 1) + qq651
     have qq746 := HeckeWeil.Money.payRight _ _ _ qq668 _ (HeckeWeil.Money.payLeft _ _ _ qq745 _ qq744)
     have qq747 := HeckeWeil.Money.payLeft _ _ _ qq729 _ (HeckeWeil.Money.payLeft _ _ _ qq743 _ qq746)
     let qq748 := HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048408891080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq745
     let qq749 := qq668 + qq748
     let qq750 := qq749 + qq743
     have qq751 := HeckeWeil.Money.payScale 38912000 2 (qq750 + qq729) (qq668 + (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048408968904000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + qq745) + qq743 + qq729) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq747
     have qq752 := HeckeWeil.Money.payLeaf 2086912000 38912000 (Real.log 1)
     have qq753 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048408968904000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq651 _ qq752)
     have qq754 := HeckeWeil.Money.payLeft _ _ _ qq743 _ (HeckeWeil.Money.payRight _ _ _ qq668 _ qq753)
     have qq755 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq751 (HeckeWeil.Money.payLeft _ _ _ qq729 _ qq754)
     have qq756 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ qq731
     have qq757 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ qq756
     have qq758 := HeckeWeil.Money.payRight _ _ _ qq701 _ (HeckeWeil.Money.payRight _ _ _ qq665 _ qq757)
     have qq760 := HeckeWeil.Money.payRight _ _ _ qq742 _ (@HeckeWeil.Money.payLeft 2048000000 _ qq646 qq648 qq34 (@HeckeWeil.Money.payRight 2048000000 qq123 _ _ qq34 (@HeckeWeil.Money.payLeaf 0 2048000000 qq34)))
     let qq761 := HeckeWeil.Money.scale 2696990720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033553621876348 1 + (HeckeWeil.Money.scale 0 qq31 + HeckeWeil.Money.scale 38912000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + qq748
     let qq762 := qq665 + (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let qq763 := qq701 + qq762
     have qq764 := HeckeWeil.Money.payLeft _ _ _ qq763 _ (HeckeWeil.Money.payRight _ _ _ qq761 _ qq760)
     have qq765 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 38912000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
       (HeckeWeil.Money.payLeaf 0 2048000000 qq31)
     have qq766 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2696990720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033553621876348 1) _ qq765
     have qq767 := HeckeWeil.Money.payLeft _ _ _ qq743 _ (HeckeWeil.Money.payLeft _ _ _ qq748 _ qq766)
     have qq768 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq764 (HeckeWeil.Money.payLeft _ _ _ qq763 _ qq767)
     have qq769 := HeckeWeil.Money.payRight _ _ _ qq742 _ (@HeckeWeil.Money.payLeft 2048000000 _ _ qq648 qq26 (@HeckeWeil.Money.payLeft 2048000000 _ _ qq123 qq26 (@HeckeWeil.Money.payLeaf 2048000000 2048000000 qq26)))
     have qq770 := HeckeWeil.Money.payLeft _ _ _ qq763 _ (HeckeWeil.Money.payRight _ _ _ qq761 _ qq769)
     have qq772 := HeckeWeil.Money.payLeft _ _ _ qq762 _ (@HeckeWeil.Money.payLeft 2048000000 _ qq659 qq700 qq44 (@HeckeWeil.Money.payLeft 2048000000 qq245 qq657 _ qq44 (@HeckeWeil.Money.payLeaf 0 2048000000 qq44)))
     let qq773 := HeckeWeil.Money.scale 4096000000 qq26
     let qq774 := qq742 + (qq773 + qq123 + qq648)
     let qq775 := qq761 + qq774
     have qq776 := HeckeWeil.Money.payLeft _ _ _ qq700 _ (@HeckeWeil.Money.payRight 2048000000 _ _ qq245 qq46 (@HeckeWeil.Money.payLeft 2048000000 _ _ qq658 qq46 (@HeckeWeil.Money.payLeaf 2048000000 2048000000 qq46)))
     have qq777 := HeckeWeil.Money.payRight _ _ _ qq775 _ (HeckeWeil.Money.payLeft _ _ _ qq762 _ qq776)
     have qq778 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq777 (@HeckeWeil.Money.payLeft 2048000000 qq775 _ _ qq31 (@HeckeWeil.Money.payLeft 2048000000 qq761 qq749 qq774 qq31 (HeckeWeil.Money.payLeft _ _ _ qq748 _ qq766)))
     let qq781 := HeckeWeil.Money.scale 4096000000 qq46
     let qq782 := qq781 + qq658
     let qq783 := qq245 + qq782
     have qq784 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ (HeckeWeil.Money.payLeaf 0 2048000000 qq399)
     have qq785 := HeckeWeil.Money.payRight _ _ _ qq783 _ (HeckeWeil.Money.payRight _ _ _ qq660 _ qq784)
     let qq786 := qq749 + qq774
     have qq787 := HeckeWeil.Money.payRight _ _ _ qq786 _ (HeckeWeil.Money.payLeft _ _ _ qq762 _ qq785)
     have qq788 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq399) _ qq693
     have qq789 := HeckeWeil.Money.payRight _ _ _ qq783 _ (HeckeWeil.Money.payRight _ _ _ qq660 _ qq788)
     have qq790 := HeckeWeil.Money.payRight _ _ _ qq786 _ (HeckeWeil.Money.payLeft _ _ _ qq762 _ qq789)
     have qq791 := HeckeWeil.Money.payLeaf 2048000000 2048000000 qq407
     have qq792 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq399 + HeckeWeil.Money.scale 2048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ qq791
     have qq793 := HeckeWeil.Money.payLeft _ _ _ qq762 _ (HeckeWeil.Money.payRight _ _ _ qq783 _ qq792)
     have qq794 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq790 (HeckeWeil.Money.payRight _ _ _ qq786 _ qq793)
     let qq796 := qq660 + (HeckeWeil.Money.scale 0 qq399 + HeckeWeil.Money.scale 2048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9)))
     have qq797 := HeckeWeil.Money.payLeft _ _ _ qq796 _ (@HeckeWeil.Money.payRight 2048000000 qq782 _ qq245 qq408 (@HeckeWeil.Money.payRight 2048000000 qq658 _ qq781 qq408 (@HeckeWeil.Money.payLeaf 2048000000 2048000000 qq408)))
     have qq798 := HeckeWeil.Money.payRight _ _ _ qq786 _ (HeckeWeil.Money.payLeft _ _ _ qq762 _ qq797)
     have qq799 := HeckeWeil.Money.payRight _ _ _ qq742 _ (@HeckeWeil.Money.payLeft 2048000000 _ _ qq648 qq34 (@HeckeWeil.Money.payRight 2048000000 qq123 _ qq773 qq34 (@HeckeWeil.Money.payLeaf 0 2048000000 qq34)))
     let qq800 := qq245 + (qq781 + HeckeWeil.Money.scale 4096000000 qq408) + qq796 + qq762
     have qq801 := HeckeWeil.Money.payLeft _ _ _ qq800 _ (HeckeWeil.Money.payRight _ _ _ qq749 _ qq799)
     have qq803 := HeckeWeil.Money.payLeft _ _ _ qq741 _ (HeckeWeil.Money.payLeaf 0 40960000 qq20)
     let qq804 := qq773 + HeckeWeil.Money.scale 2048000000 qq34 + qq648
     have qq805 := HeckeWeil.Money.payRight _ _ _ qq749 _ (HeckeWeil.Money.payLeft _ _ _ qq804 _ qq803)
     let qq806 := qq497 + qq741 + qq804
     let qq807 := qq749 + qq806 + qq800
     let qq808 := qq742 + qq804
     have qq809 := HeckeWeil.Money.payScale 40960000 1 qq807 (qq749 + qq808 + qq800) qq20 (HeckeWeil.Money.payLeft _ _ _ qq800 _ qq805)
     have qq810 := HeckeWeil.Money.payLeft _ _ _ qq804 _ (@HeckeWeil.Money.payRight 2048000000 qq741 _ qq497 qq24 (@HeckeWeil.Money.payRight 2048000000 qq644 _ _ qq24 (@HeckeWeil.Money.payLeaf 2048000000 2048000000 qq24)))
     have qq811 := HeckeWeil.Money.payLeft _ _ _ qq800 _ (HeckeWeil.Money.payRight _ _ _ qq749 _ qq810)
     let qq812 := HeckeWeil.Money.scale 4096000000 qq24
     let qq813 := HeckeWeil.Money.scale 77824000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq812
     let qq814 := qq497 + qq813 + qq804
     let qq815 := qq749 + qq814
     have qq816 := HeckeWeil.Money.payScale 40960000 50 qq807 (qq815 + qq800) qq24 qq811
     let qq820 := qq783 + qq796
     let qq821 := qq820 + qq762
     have qq822 := HeckeWeil.Money.payLeft _ _ _ qq821 _ (@HeckeWeil.Money.payRight 2048000 qq814 _ qq749 qq20 (@HeckeWeil.Money.payLeft 2048000 _ _ qq804 qq20 (@HeckeWeil.Money.payLeft 2048000 qq497 qq21 qq813 qq20
       (HeckeWeil.Money.payLeaf 0 2048000 qq20))))
     let qq823 := qq21 + qq813 + qq804
     have qq824 := HeckeWeil.Money.payScale 2048000 1 (qq815 + qq821) (qq749 + qq823 + qq821) qq20 qq822
     let qq826 := HeckeWeil.Money.scale 2086912000 (Real.log 1) + HeckeWeil.Money.scale 0 qq17
     let qq827 := HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048408891080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq826
     let qq828 := qq668 + qq827
     have qq829 := HeckeWeil.Money.payRight _ _ _ qq828 _ (@HeckeWeil.Money.payLeft 38912000 _ _ qq804 _ (@HeckeWeil.Money.payRight 38912000 _ qq813 qq21 _ (@HeckeWeil.Money.payLeft 38912000 _ _ qq812 _ qq736)))
     have qq830 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2086912000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 38912000 qq17)
     have qq831 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048408891080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq830
     have qq832 := HeckeWeil.Money.payLeft _ _ _ qq823 _ (HeckeWeil.Money.payRight _ _ _ qq668 _ qq831)
     have qq833 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq821 _ qq829) (HeckeWeil.Money.payLeft _ _ _ qq821 _ qq832)
     have qq834 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq812) _ (HeckeWeil.Money.payLeaf 2048000 38912000 qq20)
     have qq835 := HeckeWeil.Money.payRight _ _ _ qq828 _ (HeckeWeil.Money.payLeft _ _ _ qq804 _ qq834)
     have qq837 := HeckeWeil.Money.payLeaf 2048000000 2048000000 qq24
     have qq838 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ qq837
     have qq839 := HeckeWeil.Money.payLeft _ _ _ qq649 _ (HeckeWeil.Money.payRight _ _ _ qq643 _ qq838)
     have qq840 := HeckeWeil.Money.payLeft _ _ _ qq821 _ (HeckeWeil.Money.payRight _ _ _ qq828 _ qq839)
     have qq841 := HeckeWeil.Money.payRight _ _ _ (qq643 + (HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq812)) _ (@HeckeWeil.Money.payLeft 2048000000 qq646 _ qq648 qq26
       (@HeckeWeil.Money.payLeft 2048000000 _ qq773 _ qq26 (@HeckeWeil.Money.payLeaf 2048000000 2048000000 qq26)))
     have qq842 := HeckeWeil.Money.payLeft _ _ _ qq821 _ (HeckeWeil.Money.payRight _ _ _ qq828 _ qq841)
     have qq843 := HeckeWeil.Money.payRight _ _ _ qq645 _ (@HeckeWeil.Money.payRight 2048000000 qq648 _ qq646 qq36 (@HeckeWeil.Money.payLeft 2048000000 qq647 _ _ qq36 (@HeckeWeil.Money.payLeaf 2048000000 2048000000 qq36)))
     have qq844 := HeckeWeil.Money.payLeft _ _ _ qq821 _ (HeckeWeil.Money.payRight _ _ _ qq828 _ qq843)
     have qq847 := HeckeWeil.Money.payLeaf 0 38912000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq848 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 38912000 qq52 + HeckeWeil.Money.scale 0 qq53) _ qq847
     have qq849 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq848
     let qq850 := HeckeWeil.Money.scale 4096000000 qq36
     let qq851 := qq645 + (qq646 + (qq850 + HeckeWeil.Money.scale 2048000000 qq400))
     let qq852 := qq828 + qq851
     have qq853 := HeckeWeil.Money.payRight _ _ _ qq852 _ (HeckeWeil.Money.payRight _ _ _ qq820 _ qq849)
     have qq854 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 38912000 qq52) _ (HeckeWeil.Money.payLeaf 0 38912000 qq53)
     have qq855 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 38912000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq854
     have qq856 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq855
     have qq857 := HeckeWeil.Money.payRight _ _ _ qq852 _ (HeckeWeil.Money.payRight _ _ _ qq820 _ qq856)
     have qq858 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq53) _ (HeckeWeil.Money.payLeaf 38912000 38912000 qq52)
     have qq859 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq858
     have qq860 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq859
     have qq861 := HeckeWeil.Money.payRight _ _ _ qq852 _ (HeckeWeil.Money.payRight _ _ _ qq820 _ qq860)
     have qq863 := HeckeWeil.Money.payLeft _ _ _ qq851 _ (@HeckeWeil.Money.payLeft 2696990720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033553621876348 _ qq668 qq827 _
       (@HeckeWeil.Money.payLeft 2696990720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033553621876348 _ _ qq655 _
       (@HeckeWeil.Money.payLeaf 0 2696990720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033553621876348 _)))
     let qq864 := HeckeWeil.Money.scale 77824000 qq52
     let qq865 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (qq864 + HeckeWeil.Money.scale 0 qq53)
     let qq866 := qq820 + (qq865 + (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq867 := HeckeWeil.Money.scale 0 1 + qq655
     let qq868 := qq867 + qq827 + qq851 + qq866
     have qq869 := HeckeWeil.Money.payScale 389120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004841093908 6931 qq868 (qq852 + qq866) 1 (HeckeWeil.Money.payLeft _ _ _ qq866 _ qq863)
     have qq870 := HeckeWeil.Money.payLeft _ _ _ qq851 _ (@HeckeWeil.Money.payRight 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048410939080000 qq827 _ qq867 _
       (@HeckeWeil.Money.payLeft 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048410939080000 _ _ qq826 _
       (@HeckeWeil.Money.payLeaf 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048408891080000 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048410939080000 _)))
     let qq871 := qq867 + (HeckeWeil.Money.scale 7782400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096819830160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq826) + qq851 + qq866
     have qq872 := HeckeWeil.Money.payScale 389120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004841093908 10000 qq868 qq871 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ qq866 _ qq870)
     have qq874 := HeckeWeil.Money.payLeaf 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048415874770000 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048403955390000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq875 := HeckeWeil.Money.payRight _ _ _ qq867 _ (HeckeWeil.Money.payLeft _ _ _ qq826 _ qq874)
     have qq876 := HeckeWeil.Money.payLeft _ _ _ qq866 _ (HeckeWeil.Money.payLeft _ _ _ qq851 _ qq875)
     let qq877 := HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048415874770000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq826
     let qq878 := qq867 + qq877 + qq851 + qq866
     have qq879 := HeckeWeil.Money.payScale 389120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840395539 10000 qq878 qq871 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq876
     have qq880 := HeckeWeil.Money.payLeaf 0 2697379840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033553621876348 1
     have qq881 := HeckeWeil.Money.payLeft _ _ _ qq877 _ (HeckeWeil.Money.payLeft _ _ _ qq655 _ qq880)
     have qq882 := HeckeWeil.Money.payLeft _ _ _ qq866 _ (HeckeWeil.Money.payLeft _ _ _ qq851 _ qq881)
     let qq883 := qq671 + qq877 + qq851 + qq866
     have qq884 := HeckeWeil.Money.payScale 389120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840395539 6932 qq878 qq883 1 qq882
     have qq887 := HeckeWeil.Money.payLeft _ _ _ qq851 _ (@HeckeWeil.Money.payRight 4935690000 _ qq877 qq671 _ (@HeckeWeil.Money.payLeft 4935690000 _ _ qq826 _
       (@HeckeWeil.Money.payLeaf 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048410939080000 4935690000 _)))
     let qq888 := qq671 + (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048410939080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq826)
     let qq889 := qq888 + qq851
     let qq890 := qq889 + qq866
     have qq891 := HeckeWeil.Money.payScale 519000 9510 qq890 qq883 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq866 _ qq887)
     have qq892 := HeckeWeil.Money.payLeaf 0 2125824000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have qq893 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq892
     have qq894 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 9 0))) _ qq893
     have qq895 := HeckeWeil.Money.payRight _ _ _ qq820 _ (HeckeWeil.Money.payRight _ _ _ qq865 _ qq894)
     have qq896 := HeckeWeil.Money.payScale 519000 4096 qq890 (qq889 + (qq820 + (qq865 + (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 2125824000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ qq889 _ qq895)
     have qq898 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 38912000 _ _ qq864 qq53 (HeckeWeil.Money.payLeaf 0 38912000 qq53))
     have qq899 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 38912000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 2125824000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq898
     have qq900 := HeckeWeil.Money.payRight _ _ _ qq889 _ (HeckeWeil.Money.payRight _ _ _ qq820 _ qq899)
     have qq902 := HeckeWeil.Money.payRight _ _ _ qq645 _ (@HeckeWeil.Money.payRight 2048000000 _ _ qq646 qq400 (@HeckeWeil.Money.payRight 2048000000 _ _ qq850 qq400 (@HeckeWeil.Money.payLeaf 0 2048000000 qq400)))
     let qq903 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (qq864 + HeckeWeil.Money.scale 38912000 qq53) + (HeckeWeil.Money.scale 38912000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 2125824000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     have qq904 := HeckeWeil.Money.payLeft _ _ _ (qq820 + qq903) _ (HeckeWeil.Money.payRight _ _ _ qq888 _ qq902)
     have qq905 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 9))) _ (HeckeWeil.Money.payLeaf 0 2048000000 qq399)
     have qq906 := HeckeWeil.Money.payRight _ _ _ qq783 _ (HeckeWeil.Money.payRight _ _ _ qq660 _ qq905)
     have qq907 := HeckeWeil.Money.payRight _ _ _ (qq888 + (qq645 + (qq646 + (qq850 + HeckeWeil.Money.scale 0 qq400)))) _ (HeckeWeil.Money.payLeft _ _ _ qq903 _ qq906)
     have qq910 := HeckeWeil.Money.payLeaf 2048000000 2048000000 qq36
     have qq911 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq400) _ qq910
     have qq912 := HeckeWeil.Money.payRight _ _ _ qq645 _ (HeckeWeil.Money.payRight _ _ _ qq646 _ qq911)
     have qq913 := HeckeWeil.Money.payLeft _ _ _ (qq783 + qq662 + qq903) _ (HeckeWeil.Money.payRight _ _ _ qq888 _ qq912)
     have qq914 := HeckeWeil.Money.payLeft _ _ _ qq903 _ (@HeckeWeil.Money.payLeft 2048000000 qq783 _ qq662 qq44 (@HeckeWeil.Money.payLeft 2048000000 qq245 qq657 qq782 qq44 (@HeckeWeil.Money.payLeaf 0 2048000000 qq44)))
     let qq915 := qq645 + (qq646 + (qq647 + HeckeWeil.Money.scale 0 qq400))
     let qq916 := qq888 + qq915
     have qq918 := HeckeWeil.Money.payLeft _ _ _ qq662 _ (@HeckeWeil.Money.payRight 2048000000 _ qq782 qq657 qq46 (@HeckeWeil.Money.payLeft 2048000000 _ qq781 qq658 qq46 (@HeckeWeil.Money.payLeaf 2048000000 2048000000 qq46)))
     have qq919 := HeckeWeil.Money.payRight _ _ _ qq916 _ (HeckeWeil.Money.payLeft _ _ _ qq903 _ qq918)
     have qq920 := HeckeWeil.Money.payRight _ _ _ qq645 _ (@HeckeWeil.Money.payRight 2048000000 _ qq648 qq646 qq400 (@HeckeWeil.Money.payRight 2048000000 _ _ qq647 qq400 (@HeckeWeil.Money.payLeaf 0 2048000000 qq400)))
     have qq921 := HeckeWeil.Money.payLeft _ _ _ (qq663 + qq903) _ (HeckeWeil.Money.payRight _ _ _ qq888 _ qq920)
     have qq923 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 38912000 qq53) _ (HeckeWeil.Money.payLeaf 38912000 38912000 qq52)
     have qq924 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq923
     have qq925 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 38912000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 2125824000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq924
     have qq926 := HeckeWeil.Money.payRight _ _ _ (qq888 + qq650) _ (HeckeWeil.Money.payRight _ _ _ qq663 _ qq925)
     let qq927 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq664 + (HeckeWeil.Money.scale 38912000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 2125824000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 38912000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let qq928 := qq663 + qq927
     have qq929 := HeckeWeil.Money.payLeft _ _ _ qq928 _ (@HeckeWeil.Money.payLeft 38912000 qq888 _ qq650 qq17 (@HeckeWeil.Money.payRight 38912000 _ _ qq671 qq17 (@HeckeWeil.Money.payRight 38912000 qq826 qq745 _ qq17 qq830)))
     have qq931 := HeckeWeil.Money.payLeaf 2048000000 38912000 (Real.log 1)
     have qq932 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048410939080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq651 _ qq931)
     have qq933 := HeckeWeil.Money.payLeft _ _ _ qq650 _ (HeckeWeil.Money.payRight _ _ _ qq671 _ qq932)
     have qq934 := HeckeWeil.Money.payLeft _ _ _ qq650 _ (@HeckeWeil.Money.payRight 77824000 _ qq653 qq671 _ (@HeckeWeil.Money.payLeft 77824000 _ _ qq652 _
       (@HeckeWeil.Money.payLeaf 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048410939080000 77824000 _)))
     have qq935 := HeckeWeil.Money.payScale 38912000 2 (qq671 + (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048410939080000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + qq652) + qq650 + qq928) (qq672 + qq928) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq928 _ qq934)
     have qq936 := HeckeWeil.Money.payRight _ _ _ qq672 _ (@HeckeWeil.Money.payRight 38912000 qq927 _ qq663 _ (@HeckeWeil.Money.payLeft 38912000 _ qq665 _ _ (@HeckeWeil.Money.payLeft 38912000 _ _ qq664 _ qq847)))
     have qq942 := fun (qq618 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq619 : qq52 ≤ qq17) (qq620 : qq52 = qq449) (qq621 : qq36 < qq44)
       (qq622 : qq36 = qq450) (qq623 : qq20 = qq451) (qq624 : qq452 = qq453) (qq625 : qq454 = qq453) (qq626 : qq407 = qq409) (qq627 : qq399 = qq410) (qq628 : qq400 ≤ qq399) (qq629 : qq44 = qq411) (qq630 : qq26 = qq412) (qq631 : Real.log
       (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq53) (qq632 : HeckeWeil.Money.scale 9510 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (qq633 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq634 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       (qq635 : Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (qq636 : Real.log
       (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) (qq637 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
       (qq638 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq639 : Real.log 1 = 0) (qq640 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq641 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) =>
       have qq680 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq673 qq679 (@HeckeWeil.Money.flipEq _ _ qq641) :); have qq685 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq666 _ qq677)
       (HeckeWeil.Money.payRight _ _ _ qq669 _ qq684) (@HeckeWeil.Money.flipEq _ _ qq640) :); have qq691 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq690 _ qq688) (@HeckeWeil.Money.payZero 1970176000 _)
       (HeckeWeil.Money.weakenEq _ _ qq639) :); have qq692 := (HeckeWeil.Money.stepLL _ _ _ qq680 (HeckeWeil.Money.stepLL _ _ _ qq685 qq691) :); have qq710 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq696 qq709
       (@HeckeWeil.Money.weakenEq _ _ qq636) :); have qq724 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq718 qq721) (HeckeWeil.Money.payRight _ _ _ qq716 _ qq723) (@HeckeWeil.Money.flipEq _ _ qq635) :);
       have qq739 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq735 (HeckeWeil.Money.payLeft _ _ _ qq729 _ qq738) (@HeckeWeil.Money.flipEq _ _ qq634) :); have qq740 := (HeckeWeil.Money.stepLL _ _ _ qq710
       (HeckeWeil.Money.stepLL _ _ _ qq724 qq739) :); have qq759 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq755 (HeckeWeil.Money.payRight _ _ _ qq750 _ qq758) (@HeckeWeil.Money.flipEq _ _ qq633) :);
       have qq771 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq768 qq770 (HeckeWeil.Money.flipEq _ _ qq630) :); have qq779 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq775 _ qq772) qq778
       (HeckeWeil.Money.weakenEq _ _ qq629) :); have qq780 := (HeckeWeil.Money.stepLL _ _ _ qq759 (HeckeWeil.Money.stepLL _ _ _ qq771 qq779) :); have qq795 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq787 qq794
       (HeckeWeil.Money.weakenEq _ _ qq627) :); have qq802 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq786 _ qq793) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq798 qq801) (HeckeWeil.Money.weakenEq _ _ qq626) :);
       have qq817 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq809 qq816 (HeckeWeil.Money.flipEq _ _ qq625) :); have qq818 := (HeckeWeil.Money.stepLL _ _ _ qq795 (HeckeWeil.Money.stepLL _ _ _ qq802 qq817) :);
       have qq819 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq692 qq740) (HeckeWeil.Money.stepLL _ _ _ qq780 qq818) :); have qq825 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2048000 1000 _ _ qq408
       (@HeckeWeil.Money.payRight 2048000000 _ qq800 qq815 qq408 (HeckeWeil.Money.payLeft _ _ _ qq762 _ qq797))) qq824 (HeckeWeil.Money.weakenEq _ _ qq624) :); have qq836 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq833
       (HeckeWeil.Money.payLeft _ _ _ qq821 _ qq835) (HeckeWeil.Money.flipEq _ _ qq623) :); have qq845 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq840 qq842) qq844 (HeckeWeil.Money.flipEq _ _ qq622) :);
       have qq846 := (HeckeWeil.Money.stepLL _ _ _ qq825 (HeckeWeil.Money.stepLL _ _ _ qq836 qq845) :); have qq862 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq853 qq857) qq861
       (HeckeWeil.Money.flipEq _ _ qq620) :); have qq873 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq869 qq872 qq638 :); have qq885 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq879 qq884 qq637 :); have qq886 := (HeckeWeil.Money.stepLT _ _ _ qq862
       (HeckeWeil.Money.stepTT _ _ _ qq873 qq885) :); have qq897 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq891 qq896 qq632 :); have qq901 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 38912000 _ _ qq889 _
       (@HeckeWeil.Money.payRight 38912000 _ _ qq820 _ (@HeckeWeil.Money.payRight 38912000 _ _ qq865 _ qq683))) qq900 qq631 :); have qq908 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq904 qq907 qq628 :);
       have qq909 := (HeckeWeil.Money.stepLL _ _ _ qq897 (HeckeWeil.Money.stepLL _ _ _ qq901 qq908) :); have qq917 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq913 (HeckeWeil.Money.payRight _ _ _ qq916 _ qq914) qq621 :);
       have qq930 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq926 qq929 qq619 :); have qq937 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq928 _ qq933) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq935 qq936) qq618 :);
       have qq941 := (fun (qq642 : qq46 ≤ qq400) => have qq922 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq919 qq921 qq642 :); have qq938 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq917 qq922)
       (HeckeWeil.Money.stepLL _ _ _ qq930 qq937) :); have qq939 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq846 qq886) (HeckeWeil.Money.stepLT _ _ _ qq909 qq938) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepLT _ _ _ qq819 qq939) :) :); (HeckeWeil.Money.refuteLe _ _ qq941 :)
     have qq951 := fun (qq943 : qq42 = qq42) (qq944 : qq41 < qq42) => have qq946 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ qq42 (@HeckeWeil.Money.payRight 1 qq369 _ _ qq42
       (@HeckeWeil.Money.payLeaf 0 1 qq42))) qq373 (HeckeWeil.Money.weakenEq _ _ qq943) :); have qq947 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq372 _ qq371) (@HeckeWeil.Money.payRight 1 _ _ qq372 qq42
       (@HeckeWeil.Money.payRight 1 qq369 _ _ qq42 (@HeckeWeil.Money.payLeaf 0 1 qq42))) qq944 :); have qq950 := (fun (qq945 : qq39 ≤ 0) => have qq948 := (HeckeWeil.Money.stepTL _ _ _ qq947
       (@HeckeWeil.Money.payLe 1 _ _ _ qq39 _ qq382 qq383 qq945) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq946 qq948) :) :); (HeckeWeil.Money.refuteLe _ _ qq950 :)
     let qq977 := HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034216328904000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq652
     have qq978 := HeckeWeil.Money.payLeaf 2696990720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023713864154748 389120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have qq979 := HeckeWeil.Money.payLeft _ _ _ qq977 _ (HeckeWeil.Money.payLeft _ _ _ qq655 _ qq978)
     have qq980 := HeckeWeil.Money.payLeft _ _ _ qq666 _ (HeckeWeil.Money.payLeft _ _ _ qq650 _ qq979)
     let qq981 := HeckeWeil.Money.scale 2696990720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023713864154748 1 + qq655
     let qq982 := qq981 + qq977 + qq650 + qq666
     let qq983 := HeckeWeil.Money.scale 2697379840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023713864154748 1 + qq655
     let qq984 := qq983 + qq977 + qq650
     have qq985 := HeckeWeil.Money.payScale 38912000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq982 (qq984 + qq666) 1 qq980
     have qq986 := HeckeWeil.Money.payLeft _ _ _ qq666 _ (@HeckeWeil.Money.payLeft 38912000 _ _ qq650 _ (@HeckeWeil.Money.payLeft 38912000 qq981 _ qq977 _ (@HeckeWeil.Money.payRight 38912000 qq655 qq678 _ _ qq675)))
     have qq987 := HeckeWeil.Money.payScale 38912000 1 qq982 (HeckeWeil.Money.scale 2696990720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023713864154748 1 + qq678 + qq977 + qq650 + qq666)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq986
     have qq989 := HeckeWeil.Money.payLeft _ _ _ qq690 _ (@HeckeWeil.Money.payLeft 1970176000 _ _ qq650 _ (@HeckeWeil.Money.payRight 1970176000 _ qq977 qq981 _ (@HeckeWeil.Money.payRight 1970176000 _ qq652 _ _
       (HeckeWeil.Money.payLeft _ _ _ qq651 _ qq686))))
     have qq992 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034216328904000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq651 _ qq697)
     have qq993 := HeckeWeil.Money.payLeft _ _ _ qq650 _ (HeckeWeil.Money.payRight _ _ _ qq981 _ qq992)
     have qq994 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq702 _ qq993) (@HeckeWeil.Money.payNeg 2048000000 _ _ _ (@HeckeWeil.Money.payRight 2048000000 qq717 qq702 _ _ qq706))
     have qq996 := HeckeWeil.Money.payLeaf 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034214280904000 2048000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq997 := HeckeWeil.Money.payRight _ _ _ qq981 _ (HeckeWeil.Money.payLeft _ _ _ qq707 _ qq996)
     have qq998 := HeckeWeil.Money.payLeft _ _ _ qq717 _ (HeckeWeil.Money.payLeft _ _ _ qq650 _ qq997)
     have qq999 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2048000000 1 _ _ _ (@HeckeWeil.Money.payRight 2048000000 _ qq717 _ _ qq714)) qq998
     have qq1001 := HeckeWeil.Money.payScale 38912000 2 (qq981 + (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034214280904000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + qq707) + qq650 + qq729) (qq981 + (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034214280904000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + qq707) + qq650 + (qq701 + (qq665 + (HeckeWeil.Money.scale 77824000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2048000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 9 0)) + (HeckeWeil.Money.scale 77824000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
       (HeckeWeil.Money.NormLemma.qp 4 0)) (@HeckeWeil.Money.payRight 77824000 qq729 _ _ _ qq728)
     have qq1002 := HeckeWeil.Money.payRight _ _ _ (qq981 + (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034214280904000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + qq707) + qq650) _ qq734
     have qq1003 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1001 qq1002
     have qq1004 := HeckeWeil.Money.payRight _ _ _ (qq981 + (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034214280904000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + qq707)) _ (HeckeWeil.Money.payLeft _ _ _ qq649 _ qq737)
     have qq1008 := HeckeWeil.Money.payLeaf 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034214203080000 77824000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1009 := HeckeWeil.Money.payRight _ _ _ qq981 _ (HeckeWeil.Money.payLeft _ _ _ qq745 _ qq1008)
     have qq1010 := HeckeWeil.Money.payLeft _ _ _ qq729 _ (HeckeWeil.Money.payLeft _ _ _ qq743 _ qq1009)
     let qq1011 := HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034214203080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq745
     let qq1012 := qq981 + qq1011
     have qq1013 := HeckeWeil.Money.payScale 38912000 2 (qq1012 + qq743 + qq729) (qq981 + (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034214280904000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + qq745) + qq743 + qq729) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq1010
     have qq1014 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034214280904000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq651 _ qq752)
     have qq1015 := HeckeWeil.Money.payLeft _ _ _ qq743 _ (HeckeWeil.Money.payRight _ _ _ qq981 _ qq1014)
     have qq1016 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1013 (HeckeWeil.Money.payLeft _ _ _ qq729 _ qq1015)
     have qq1018 := HeckeWeil.Money.payLeft _ _ _ qq763 _ (@HeckeWeil.Money.payLeft 2048000000 _ qq1012 qq743 qq31 (@HeckeWeil.Money.payLeft 2048000000 _ qq981 qq1011 qq31 (@HeckeWeil.Money.payRight 2048000000 _ qq655 _ qq31 qq765)))
     have qq1019 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2048000000 _ _ qq763 qq34 (@HeckeWeil.Money.payRight 2048000000 _ qq743 _ qq34 qq760)) qq1018
     have qq1021 := HeckeWeil.Money.payLeft _ _ _ (qq783 + qq700 + qq762) _ (@HeckeWeil.Money.payLeft 2048000000 _ qq1012 qq774 qq31 (@HeckeWeil.Money.payLeft 2048000000 _ qq981 qq1011 qq31
       (@HeckeWeil.Money.payRight 2048000000 _ qq655 _ qq31 qq765)))
     have qq1022 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2048000000 _ _ _ qq46 (HeckeWeil.Money.payLeft _ _ _ qq762 _ qq776)) qq1021
     have qq1029 := HeckeWeil.Money.payRight _ _ _ qq1012 _ (@HeckeWeil.Money.payLeft 2048000 _ _ qq804 qq20 (@HeckeWeil.Money.payLeft 2048000 qq497 qq21 qq813 qq20 (HeckeWeil.Money.payLeaf 0 2048000 qq20)))
     have qq1030 := HeckeWeil.Money.payScale 2048000 1 (qq1012 + qq814 + qq821) (qq1012 + qq823 + qq821) qq20 (HeckeWeil.Money.payLeft _ _ _ qq821 _ qq1029)
     let qq1032 := HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034214203080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq826
     let qq1033 := qq981 + qq1032
     have qq1034 := HeckeWeil.Money.payRight _ _ _ qq1033 _ (@HeckeWeil.Money.payLeft 38912000 _ _ qq804 _ (@HeckeWeil.Money.payRight 38912000 _ qq813 qq21 _ (@HeckeWeil.Money.payLeft 38912000 _ _ qq812 _ qq736)))
     have qq1035 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034214203080000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq830
     have qq1036 := HeckeWeil.Money.payLeft _ _ _ qq823 _ (HeckeWeil.Money.payRight _ _ _ qq981 _ qq1035)
     have qq1037 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq821 _ qq1034) (HeckeWeil.Money.payLeft _ _ _ qq821 _ qq1036)
     have qq1041 := HeckeWeil.Money.payLeaf 0 2696990720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023713864154748 1
     have qq1042 := HeckeWeil.Money.payLeft _ _ _ qq1032 _ (HeckeWeil.Money.payLeft _ _ _ qq655 _ qq1041)
     have qq1043 := HeckeWeil.Money.payLeft _ _ _ qq866 _ (HeckeWeil.Money.payLeft _ _ _ qq851 _ qq1042)
     let qq1044 := qq867 + qq1032 + qq851 + qq866
     have qq1045 := HeckeWeil.Money.payScale 389120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003421420308 6931 qq1044 (qq1033 + qq851 + qq866) 1 qq1043
     have qq1046 := HeckeWeil.Money.payLeft _ _ _ qq851 _ (@HeckeWeil.Money.payRight 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034214203080000 qq1032 _ qq867 _
       (@HeckeWeil.Money.payLeft 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034214203080000 _ _ qq826 _
       (@HeckeWeil.Money.payLeaf 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034214203080000 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034214203080000 _)))
     let qq1047 := qq867 + (HeckeWeil.Money.scale 7782400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068428406160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq826) + qq851 + qq866
     have qq1048 := HeckeWeil.Money.payScale 389120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003421420308 10000 qq1044 qq1047 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ qq866 _ qq1046)
     have qq1050 := HeckeWeil.Money.payLeaf 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034219138770000 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034209267390000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1051 := HeckeWeil.Money.payRight _ _ _ qq867 _ (HeckeWeil.Money.payLeft _ _ _ qq826 _ qq1050)
     have qq1052 := HeckeWeil.Money.payLeft _ _ _ qq866 _ (HeckeWeil.Money.payLeft _ _ _ qq851 _ qq1051)
     let qq1053 := HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034219138770000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq826
     let qq1054 := qq867 + qq1053 + qq851 + qq866
     have qq1055 := HeckeWeil.Money.payScale 389120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003420926739 10000 qq1054 qq1047 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq1052
     have qq1056 := HeckeWeil.Money.payLeaf 0 2697379840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023713864154748 1
     have qq1057 := HeckeWeil.Money.payLeft _ _ _ qq1053 _ (HeckeWeil.Money.payLeft _ _ _ qq655 _ qq1056)
     have qq1058 := HeckeWeil.Money.payLeft _ _ _ qq866 _ (HeckeWeil.Money.payLeft _ _ _ qq851 _ qq1057)
     let qq1059 := qq983 + qq1053 + qq851 + qq866
     have qq1060 := HeckeWeil.Money.payScale 389120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003420926739 6932 qq1054 qq1059 1 qq1058
     have qq1063 := HeckeWeil.Money.payLeaf 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034214203080000 4935690000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1064 := HeckeWeil.Money.payRight _ _ _ qq983 _ (HeckeWeil.Money.payLeft _ _ _ qq826 _ qq1063)
     have qq1065 := HeckeWeil.Money.payLeft _ _ _ qq866 _ (HeckeWeil.Money.payLeft _ _ _ qq851 _ qq1064)
     have qq1066 := HeckeWeil.Money.payScale 519000 9510 (qq983 + qq1032 + qq851 + qq866) qq1059 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq1065
     have qq1068 := HeckeWeil.Money.payRight _ _ _ (qq983 + qq1032 + qq851) _ (@HeckeWeil.Money.payRight 38912000 _ _ qq820 _ (@HeckeWeil.Money.payRight 38912000 _ _ qq865 _ qq683))
     have qq1069 := HeckeWeil.Money.payRight _ _ _ (qq983 + qq1032 + qq851) _ (HeckeWeil.Money.payRight _ _ _ qq820 _ qq899)
     have qq1072 := HeckeWeil.Money.payRight _ _ _ (qq657 + qq782 + qq662) _ qq925
     have qq1073 := HeckeWeil.Money.payRight _ _ _ (qq983 + qq1032 + qq915) _ qq1072
     have qq1074 := HeckeWeil.Money.payLeft _ _ _ (qq657 + qq782 + qq662 + qq927) _ (@HeckeWeil.Money.payLeft 38912000 _ _ qq915 qq17 (@HeckeWeil.Money.payRight 38912000 qq1032 qq1011 qq983 qq17 qq1035))
     have qq1077 := HeckeWeil.Money.payLeft _ _ _ qq915 _ (@HeckeWeil.Money.payRight 2048000000 qq1011 _ qq983 _ (@HeckeWeil.Money.payLeft 2048000000 _ _ qq745 _
       (@HeckeWeil.Money.payLeaf 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034214203080000 2048000000 _)))
     have qq1078 := HeckeWeil.Money.payScale 2048000000 1 (qq983 + qq1011 + qq915 + qq928) (qq983 + (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034216251080000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq745) + qq915 + qq928) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq928 _ qq1077)
     have qq1079 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1078 (@HeckeWeil.Money.payLeft 2048000000 _ _ qq928 qq400 (@HeckeWeil.Money.payRight 2048000000 qq915 qq650 _ qq400 qq920))
     have qq1081 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034216251080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq651 _ qq931)
     have qq1082 := HeckeWeil.Money.payLeft _ _ _ qq650 _ (HeckeWeil.Money.payRight _ _ _ qq983 _ qq1081)
     have qq1083 := HeckeWeil.Money.payLeft _ _ _ qq650 _ (@HeckeWeil.Money.payRight 77824000 _ qq977 qq983 _ (@HeckeWeil.Money.payLeft 77824000 _ _ qq652 _
       (@HeckeWeil.Money.payLeaf 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034216251080000 77824000 _)))
     have qq1084 := HeckeWeil.Money.payScale 38912000 2 (qq983 + (HeckeWeil.Money.scale 3891200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034216251080000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + qq652) + qq650 + qq928) (qq984 + qq928) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq928 _ qq1083)
     have qq1085 := HeckeWeil.Money.payRight _ _ _ qq984 _ (@HeckeWeil.Money.payRight 38912000 qq927 _ qq663 _ (@HeckeWeil.Money.payLeft 38912000 _ qq665 _ _ (@HeckeWeil.Money.payLeft 38912000 _ _ qq664 _ qq847)))
     have qq1086 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1084 qq1085
     have qq1093 := fun (qq952 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq953 : qq52 ≤ qq17) (qq954 : qq52 = qq449) (qq955 : qq36 < qq44)
       (qq956 : qq36 = qq450) (qq957 : qq20 = qq451) (qq958 : qq452 = qq453) (qq959 : qq454 = qq453) (qq960 : qq407 = qq409) (qq961 : qq399 = qq410) (qq962 : qq400 ≤ qq399) (qq963 : qq44 = qq411) (qq964 : qq26 = qq412) (qq965 : Real.log
       (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq53) (qq966 : HeckeWeil.Money.scale 9510 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (qq967 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq968 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       (qq969 : Real.log (HeckeWeil.Money.NormLemma.qp 9 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (qq970 : Real.log
       (HeckeWeil.Money.NormLemma.qp 0 9) = Real.log 1 + -Real.log (HeckeWeil.Money.NormLemma.qp 9 0)) (qq971 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
       (qq972 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq973 : Real.log 1 = 0) (qq974 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq975 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) =>
       have qq988 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq985 qq987 (@HeckeWeil.Money.flipEq _ _ qq975) :); have qq990 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq989 (@HeckeWeil.Money.payZero 1970176000 _)
       (HeckeWeil.Money.weakenEq _ _ qq973) :); have qq991 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 38912000 _ qq982 _ _ _ qq986 (@HeckeWeil.Money.payRight 38912000 qq666 qq690 _ _ qq684)
       (@HeckeWeil.Money.flipEq _ _ qq974)) qq990 :); have qq995 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2048000000 qq702 qq690 _ _ qq695) qq994 (@HeckeWeil.Money.weakenEq _ _ qq970) :);
       have qq1000 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq999 (@HeckeWeil.Money.payRight 2048000000 _ _ _ _ qq723) (@HeckeWeil.Money.flipEq _ _ qq969) :); have qq1005 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1003
       (HeckeWeil.Money.payLeft _ _ _ qq729 _ qq1004) (HeckeWeil.Money.flipEq _ _ qq968) :); have qq1006 := (HeckeWeil.Money.stepLL _ _ _ qq995 (HeckeWeil.Money.stepLL _ _ _ qq1000 qq1005) :); have qq1007 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq988 qq991) qq1006 :); have qq1017 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1016 (@HeckeWeil.Money.payRight 38912000 qq729 qq763 _ _ qq758) (@HeckeWeil.Money.flipEq _ _ qq967) :);
       have qq1020 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1019 (@HeckeWeil.Money.payLeft 2048000000 _ _ qq763 qq26 (@HeckeWeil.Money.payRight 2048000000 _ qq774 _ qq26 qq769)) (HeckeWeil.Money.flipEq _ _ qq964) :);
       have qq1023 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2048000000 _ qq763 _ qq44 qq772) qq1022 (HeckeWeil.Money.weakenEq _ _ qq963) :); have qq1024 := (HeckeWeil.Money.stepLL _ _ _ qq1017
       (HeckeWeil.Money.stepLL _ _ _ qq1020 qq1023) :); have qq1025 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2048000000 qq821 _ _ qq407 qq793) (@HeckeWeil.Money.payPlus 2048000000 _ _ _ qq408 qq34
       (@HeckeWeil.Money.payRight 2048000000 qq821 qq800 _ qq408 (HeckeWeil.Money.payLeft _ _ _ qq762 _ qq797)) (@HeckeWeil.Money.payLeft 2048000000 _ _ qq800 qq34 (@HeckeWeil.Money.payRight 2048000000 qq774 qq808 qq1012 qq34 qq799)))
       (HeckeWeil.Money.weakenEq _ _ qq960) :); have qq1026 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 40960000 1 _ _ qq20 (@HeckeWeil.Money.payLeft 40960000 _ _ qq800 qq20
       (@HeckeWeil.Money.payRight 40960000 qq806 qq808 qq1012 qq20 (HeckeWeil.Money.payLeft _ _ _ qq804 _ qq803)))) (@HeckeWeil.Money.payScale 40960000 50 _ _ qq24 (@HeckeWeil.Money.payLeft 2048000000 _ _ qq800 qq24
       (@HeckeWeil.Money.payRight 2048000000 qq806 qq814 qq1012 qq24 qq810))) (HeckeWeil.Money.flipEq _ _ qq959) :); have qq1027 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 2048000000 _ _ _ qq399 qq410
       (@HeckeWeil.Money.payRight 2048000000 _ _ _ qq399 (HeckeWeil.Money.payLeft _ _ _ qq762 _ qq785)) (@HeckeWeil.Money.payPlus 2048000000 _ _ _ _ qq407 (@HeckeWeil.Money.payRight 2048000000 _ qq821 _ _
       (HeckeWeil.Money.payLeft _ _ _ qq762 _ qq789)) (@HeckeWeil.Money.payRight 2048000000 qq821 _ _ qq407 qq793)) (@HeckeWeil.Money.weakenEq qq399 qq410 qq961)) (HeckeWeil.Money.stepLL _ _ _ qq1025 qq1026) :);
       have qq1028 := (HeckeWeil.Money.stepLL _ _ _ qq1007 (HeckeWeil.Money.stepLL _ _ _ qq1024 qq1027) :); have qq1031 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2048000 1000 _ _ qq408
       (@HeckeWeil.Money.payRight 2048000000 qq821 qq800 _ qq408 (HeckeWeil.Money.payLeft _ _ _ qq762 _ qq797))) qq1030 (HeckeWeil.Money.weakenEq _ _ qq958) :); have qq1038 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1037
       (@HeckeWeil.Money.payLeft 38912000 _ _ qq821 qq20 (@HeckeWeil.Money.payRight 38912000 _ _ qq1033 qq20 (HeckeWeil.Money.payLeft _ _ _ qq804 _ qq834))) (HeckeWeil.Money.flipEq _ _ qq957) :);
       have qq1039 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payPlus 2048000000 _ _ _ qq24 qq26 (@HeckeWeil.Money.payLeft 2048000000 _ _ qq821 qq24 (@HeckeWeil.Money.payRight 2048000000 qq650 _ qq1033 qq24 qq839))
       (@HeckeWeil.Money.payLeft 2048000000 _ _ qq821 qq26 (@HeckeWeil.Money.payRight 2048000000 _ _ qq1033 qq26 qq841))) (@HeckeWeil.Money.payLeft 2048000000 _ _ qq821 qq36
       (@HeckeWeil.Money.payRight 2048000000 qq650 qq851 qq1033 qq36 qq843)) (HeckeWeil.Money.flipEq _ _ qq956) :); have qq1040 := (HeckeWeil.Money.stepLL _ _ _ qq1031 (HeckeWeil.Money.stepLL _ _ _ qq1038 qq1039) :);
       have qq1049 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1045 qq1048 qq972 :); have qq1061 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1055 qq1060 qq971 :); have qq1062 := (HeckeWeil.Money.stepLT _ _ _
       (@HeckeWeil.Money.payLe 38912000 _ _ _ qq449 qq52 (@HeckeWeil.Money.payPlus 38912000 _ _ _ _ qq53 (@HeckeWeil.Money.payRight 38912000 _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq820 _ qq849))
       (@HeckeWeil.Money.payRight 38912000 _ qq821 _ qq53 (HeckeWeil.Money.payRight _ _ _ qq820 _ qq856))) (@HeckeWeil.Money.payRight 38912000 _ qq866 _ qq52 (HeckeWeil.Money.payRight _ _ _ qq820 _ qq860))
       (@HeckeWeil.Money.flipEq qq52 qq449 qq954)) (HeckeWeil.Money.stepTT _ _ _ qq1049 qq1061) :); have qq1067 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1066 (@HeckeWeil.Money.payScale 519000 4096 _ _ _
       (@HeckeWeil.Money.payRight 2125824000 qq866 _ _ _ qq895)) qq966 :); have qq1070 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1068 qq1069 qq965 :); have qq1071 := (HeckeWeil.Money.stepLL _ _ _ qq1070
       (@HeckeWeil.Money.payLe 2048000000 _ _ _ qq400 qq399 (@HeckeWeil.Money.payLeft 2048000000 _ _ _ qq400 (@HeckeWeil.Money.payRight 2048000000 _ qq851 _ qq400 qq902)) (@HeckeWeil.Money.payRight 2048000000 _ _ _ qq399
       (HeckeWeil.Money.payLeft _ _ _ qq903 _ qq906)) qq962) :); have qq1075 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1073 qq1074 qq953 :); have qq1076 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 2047999999 _ _ _ qq36 qq44
       (@HeckeWeil.Money.payLeft 2048000000 _ _ _ qq36 (@HeckeWeil.Money.payRight 2048000000 qq915 _ _ qq36 qq912)) (@HeckeWeil.Money.payRight 2048000000 _ _ _ qq44 qq914) qq955) qq1075 :); have qq1087 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ qq928 _ qq1082) qq1086 qq952 :); have qq1092 := (fun (qq976 : qq46 ≤ qq457) => have qq1080 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2048000000 qq928 _ _ qq46
       (@HeckeWeil.Money.payLeft 2048000000 qq663 _ qq927 qq46 qq918)) qq1079 qq976 :); have qq1088 := (HeckeWeil.Money.stepTL _ _ _ qq1076 (HeckeWeil.Money.stepLL _ _ _ qq1080 qq1087) :); have qq1089 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq1067 qq1071) qq1088 :); have qq1090 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq1040 qq1062) qq1089 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq1028 qq1090) :) :);
       (HeckeWeil.Money.refuteLe _ _ qq1092 :)
     have qq1097 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 qq372 _ _ qq39 (@HeckeWeil.Money.payLeaf 2 2 qq39)) (@HeckeWeil.Money.payRight 2 _ _ _ qq41 (@HeckeWeil.Money.payLeft 2 qq375 _ qq369 qq41
       (@HeckeWeil.Money.payLeaf 2 2 qq41)))
     have qq1099 := HeckeWeil.Money.payScale 1 2 (HeckeWeil.Money.scale 4 qq39 + (qq375 + qq369)) (HeckeWeil.Money.scale 4 qq39 + (HeckeWeil.Money.scale 4 qq41 + qq369)) qq41 (@HeckeWeil.Money.payRight 2 _ _ _ qq41
       (@HeckeWeil.Money.payLeft 2 qq375 _ qq369 qq41 (@HeckeWeil.Money.payLeaf 2 2 qq41)))
     have qq1104 := fun (qq1094 : qq42 = qq42) (qq1095 : qq375 < qq42) => have qq1098 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ qq372 qq42 (@HeckeWeil.Money.payRight 2 qq369 _ qq375 qq42
       (@HeckeWeil.Money.payLeaf 0 2 qq42))) qq1097 (HeckeWeil.Money.weakenEq _ _ qq1094) :); have qq1100 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1099 (@HeckeWeil.Money.payRight 1 _ _ _ qq42 (@HeckeWeil.Money.payRight 1 qq369 _ qq375 qq42
       (@HeckeWeil.Money.payLeaf 0 1 qq42))) qq1095 :); have qq1103 := (fun (qq1096 : qq372 < qq42) => have qq1101 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ qq39 (@HeckeWeil.Money.payLeft 2 qq372 _ _ qq39
       (@HeckeWeil.Money.payLeaf 2 2 qq39))) (@HeckeWeil.Money.payRight 1 _ _ qq372 qq42 (@HeckeWeil.Money.payRight 1 _ _ qq375 qq42 (@HeckeWeil.Money.payLeaf 1 1 qq42))) qq1096 :); have qq1102 := (HeckeWeil.Money.stepLT _ _ _ qq1098
       (HeckeWeil.Money.stepTT _ _ _ qq1100 qq1101) :); (HeckeWeil.Money.crash _ qq1102 :) :); (HeckeWeil.Money.refuteLt _ _ qq1103 :)
     have qq1105 := HeckeWeil.Money.protectCut _ qq592 (HeckeWeil.Money.protectCut _ qq617) (HeckeWeil.Money.protectCut _ qq942) (HeckeWeil.Money.protectCut _ qq951) (HeckeWeil.Money.protectCut _ qq1093)
       (HeckeWeil.Money.protectCut _ qq1104)
     have qq1106 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 999) (HeckeWeil.Money.protectCut _ qq201 qq219)
     have qq1107 := HeckeWeil.Money.DB.mulPP _ _ qq1106 (scale_pos c.q)
     have qq1108 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 9 qq397) qq1107
     have qq1109 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ qq201 qq219)
     have qq1110 := HeckeWeil.Money.DB.logPosLe _ _ qq131 (HeckeWeil.Money.weakenEq _ _ qq130)
     have qq1111 := @Flag._proof_1 qqi1 qqi2 u d c
     have qq1112 := @Cut._proof_1 qqi1 qqi2 u d c
     have qq1113 := @Flag._proof_2 qqi1 qqi2 u d c
     have qq1114 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (size Y) 2) qq251
     have qq1115 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq1114 (HeckeWeil.Money.NormLemma.rr qq3)
     have qq1116 := HeckeWeil.Money.Translate.yes _ _ qq1115 (@Pulse.size_sq qqi1 qqi2 _ _ _ _ seed)
     have qq1117 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have qq1119 := HeckeWeil.Money.Translate.rpowN (size (Duo.fst m w)) 2
     have qq1120 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 1 : ℝ) :)
     have qq1121 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
     have qq1122 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
     have qq1123 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
     have qq1124 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ qq1122 qq1123
     have qq1125 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ qq1121 qq1124)
     have qq1126 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq1125) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
     have qq1127 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq1126
     have qq1128 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
     have qq1129 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1120 (HeckeWeil.Money.NormLemma.tr _ _ _ qq1127 qq1128)
     have qq1130 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) qq1129
     have qq1131 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq3) qq1130
     have qq1132 := HeckeWeil.Money.NormLemma.ticomm qq3 (HeckeWeil.Money.NormLemma.qp 0 9)
     have qq1133 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 3 : ℝ) :)
     have qq1134 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 2)
     have qq1135 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 2
     have qq1136 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1135 (HeckeWeil.Money.NormLemma.qp_pow 9 0 3 999 0 rfl)
     have qq1137 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 3) (HeckeWeil.Money.NormLemma.tr _ _ _ qq1134 qq1136)
     have qq1138 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq1137) (HeckeWeil.Money.NormLemma.qp_inv 999 0)
     have qq1139 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq1138
     have qq1140 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 999)
     have qq1141 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1133 (HeckeWeil.Money.NormLemma.tr _ _ _ qq1139 qq1140)
     have qq1142 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 3) qq1141
     have qq1143 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq19 (@HeckeWeil.Money.NormLemma.co₂ _ qq16 qq16 _ _ (@HeckeWeil.Money.NormLemma.rr qq16) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm qq16 _)) qq1142
     have qq1144 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq1131 qq1132) qq1143
     have qq1145 := HeckeWeil.Money.NormLemma.tr _ _ _ qq1144 (@HeckeWeil.Money.NormLemma.tr _ _ qq398 (@HeckeWeil.Money.NormLemma.tiass _ qq3 qq396) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq397 (@HeckeWeil.Money.NormLemma.rr _)
       (@HeckeWeil.Money.NormLemma.ticomm qq3 qq396)))
     have qq1146 := HeckeWeil.Money.Translate.r_le _ (@HMul.hMul ℝ ℝ ℝ _ (qq3 * 0.1) (@HPow.hPow ℝ ℝ ℝ _ (Param.L u.base) 0.001)) _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq1119 qq254) qq1145
     have qq1147 := @congrArg _ Prop _ _ (fun (_a : ℝ) => @LE.le ℝ _ (size (Duo.fst m w) ^ 2) (@HMul.hMul ℝ ℝ ℝ _ _a (@HPow.hPow ℝ ℝ ℝ _ (Param.L u.base) 0.001)) :) (@rate_flag qqi1 qqi2 u d c)
     have qq1148 := HeckeWeil.Money.Translate.yes _ _ qq1146 (Eq.mp qq1147 (Chi.Opp.small o))
     have qq1151 := HeckeWeil.Money.payLeaf 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999356090616000 102400000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq1152 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000 (Real.log 1)) _ qq1151
     have qq1153 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq1152
     have qq1154 := HeckeWeil.Money.payLeft _ _ _ qq29 _ (HeckeWeil.Money.payRight _ _ _ qq62 _ qq1153)
     let qq1155 := qq560 + qq56
     have qq1156 := HeckeWeil.Money.payScale 102400000 1 (qq354 + qq1155) (qq63 + qq1155) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ qq1155 _ qq1154)
     have qq1157 := HeckeWeil.Money.payLeft _ _ _ qq56 _ (@HeckeWeil.Money.payRight 102400000 _ qq48 qq38 _ (@HeckeWeil.Money.payLeft 102400000 _ qq40 qq47 _ qq360))
     have qq1158 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq1156 (HeckeWeil.Money.payRight _ _ _ qq63 _ qq1157)
     have qq1164 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 4 qq39 + (HeckeWeil.Money.scale 4 qq41 + qq369))
     have qq1165 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq41) _ (HeckeWeil.Money.payLeaf 0 1 qq42)
     have qq1166 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq39) _ qq1165
     have qq1168 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq42) _ (HeckeWeil.Money.payLeaf 2 2 qq41)
     have qq1169 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 qq39) _ qq1168
     have qq1170 := HeckeWeil.Money.payZero 2 (HeckeWeil.Money.scale 4 qq39 + (qq375 + HeckeWeil.Money.scale 1 qq42))
     have qq1175 := fun (qq1159 : qq42 = qq42) (qq1160 : 0 < qq42) (qq1161 : qq41 ≤ 0) => have qq1163 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ qq372 qq42 (@HeckeWeil.Money.payRight 2 qq369 _ qq375 qq42
       (@HeckeWeil.Money.payLeaf 0 2 qq42))) qq1097 (HeckeWeil.Money.weakenEq _ _ qq1159) :); have qq1167 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq1164 qq1166 qq1160 :);
       have qq1171 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq1169 qq1170 qq1161 :); have qq1174 := (fun (qq1162 : qq372 < qq42) => have qq1172 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ qq39
       (@HeckeWeil.Money.payLeft 2 qq372 _ _ qq39 (@HeckeWeil.Money.payLeaf 2 2 qq39))) (@HeckeWeil.Money.payRight 1 _ _ qq372 qq42 (@HeckeWeil.Money.payRight 1 _ _ qq375 qq42 (@HeckeWeil.Money.payLeaf 1 1 qq42))) qq1162 :);
       have qq1173 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq1163 qq1167) (HeckeWeil.Money.stepLT _ _ _ qq1171 qq1172) :); (HeckeWeil.Money.crash _ qq1173 :) :); (HeckeWeil.Money.refuteLt _ _ qq1174 :)
     have qq1182 := fun (qq14 : (¬ParamV.P u * (size Y ^ 2 + qq10 ^ 2 + 2 * 0) ≤ qq5 :)) => have qq277 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq276 qq14) :); have qq278 := (HeckeWeil.Money.stepTL _ _ _
       (HeckeWeil.Money.DB.mulPP _ _ qq237 qq136) (HeckeWeil.Money.relax _ _ qq277) :); have qq279 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq278) :);
       have qq280 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq244 qq249 qq279 :); have qq330 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq280 qq298) qq329 :); have qq358 := (HeckeWeil.Money.DB.logPosLt _ _
       (HeckeWeil.Money.DB.mulPP _ _ qq237 qq136) qq277 :); have qq359 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq355 qq357 qq358 :); have qq1118 := (HeckeWeil.Money.protectCut _ qq446 qq1105 (HeckeWeil.Money.DB.mulLogP _ _ qq1108)
       (HeckeWeil.Money.DB.mulLogP _ _ qq278) (HeckeWeil.Money.protectCut _ qq393 qq278 qq394) (HeckeWeil.Money.DB.mulLogP _ _ qq1107) qq1106 qq1109 (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _
       (HeckeWeil.Money.Bridge.dyadic _ _ _ qq156 2) HeckeWeil.Money.DB.onePos qq167) qq218 (HeckeWeil.Money.DB.mulLogP _ _ qq136) qq136 qq1110 (HeckeWeil.Money.DB.rpLog _ _ _ qq215 qq216) (@HeckeWeil.Money.DB.logPosLe _ qq50
       (@Real.exp_pos _) qq175) qq323 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl) (HeckeWeil.Money.LogConst.splitLog 9 4 1 1 rfl)
       (HeckeWeil.Money.LogConst.ratLog 0 9) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one qq1116 qq277 (@Real.log_exp _) qq1117 (HeckeWeil.Money.NormLemma.qp_pos 0 999) (HeckeWeil.Money.NormLemma.rr qq42)
       (HeckeWeil.Money.DB.mulScale 99 0 qq16) :); have qq1149 := (HeckeWeil.Money.protectCut _ qq387 (HeckeWeil.Money.NormLemma.rr qq42) (HeckeWeil.Money.protectCut _ qq393 qq278 qq394)
       (HeckeWeil.Money.protectCut _ qq405 qq1118 qq1148) :); have qq1150 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq354 _ qq362) qq364 (HeckeWeil.Money.DB.logPosLe _ _ qq1149 qq1116) :);
       have qq1176 := (HeckeWeil.Money.protectCut _ qq1175 (HeckeWeil.Money.NormLemma.rr qq42) (HeckeWeil.Money.protectCut _ qq393 qq278 qq394) (HeckeWeil.Money.protectCut _ qq405 qq1118 qq1148) :);
       have qq1177 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right qq42) _ qq372 _ qq566 (HeckeWeil.Money.protectCut _ qq393 qq278 qq394) qq1176 :); have qq1178 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payRight 102400000 _ _ qq354 qq46 (@HeckeWeil.Money.payLeft 102400000 qq560 _ qq56 qq46 (HeckeWeil.Money.payRight _ _ _ qq38 _ qq554))) qq1158 qq1177 :); have qq1179 := (HeckeWeil.Money.stepTL _ _ _ qq359
       (HeckeWeil.Money.stepLL _ _ _ qq1150 qq1178) :); have qq1180 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq345 qq352) qq1179 :); have qq1181 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq113 qq241) (HeckeWeil.Money.stepTT _ _ _ qq330 qq1180) :); (HeckeWeil.Money.crash _ qq1181 :)
     have qq1183 := Eq.mpr (id qq13) (Classical.byContradiction qq1182)
     exact Eq.mpr (id qq9) (Eq.mpr (id qq12) qq1183))
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2
     let qq1 := c.S.W
     have qq2 := @Cabinet.sound (ActDataV.script d) c.S.toCabinet
     have qq3 := @WC.hFull (FinPlace (ActDataV.script d).K) (Script.wt (ActDataV.script d)) qq1 ((day c w).v)
     have qq4 := @instFThOfFlagTheory (Stage.Obj.Cut (WC.Contour.bar (Board.Eye.face (day c w)) (day c w).v (day c w).depth)) qqi2
     have qq5 := @instFThOfFlagTheory (Stage.Obj.Cut (Board.Eye.bar (day c w))) qqi2
     have qq6 := @Board.Eye.iris._proof_1 (ActDataV.script d) qq1
     have qq7 := @Board.Eye.iris._proof_4 (ActDataV.script d) qq1 ((slot c).val) ((P c).toBoard) (day c w) qqi2
     let qq8 := scale c.q
     let qq9 := qq8 * ParamV.P u
     have qq10 := @wind_iris qqi1 qqi2 u d c w a (cadd Y (Duo.fst m w))
     have qq11 := @congrArg _ Prop _ _ (fun (_a : F (Stage.Obj.Cut (WC.Contour.bar (Board.Eye.face (day c w)) (day c w).v (day c w).depth))) => @LE.le ℝ _ (dist _a (push (Board.Eye.trace (day c w)) (cadd Y (Duo.fst m w))) ^ 2)
       (@HDiv.hDiv ℝ ℝ ℝ _ qq9 (@HPow.hPow ℝ ℝ ℝ _ (Param.L u.base) 0.15)) :) (Eq.symm qq10)
     have qq12 := @WC.cFull (FinPlace (ActDataV.script d).K) (Script.wt (ActDataV.script d)) qq1
     have qq13 := @instFThOfFlagTheory (Stage.Obj.Cut (P c).obj) qqi2
     let qq14 := dist (BAction.route (P c).toBAction (ripple c w a) (cadd Y (Duo.fst m w))) (cadd Y (Duo.fst m w))
     have qq15 := @congrArg _ Prop _ (ParamV.P u) (fun (_a : ℝ) => @LE.le ℝ _ (_a * qq14 ^ 2) (@HDiv.hDiv ℝ ℝ ℝ _ qq9 (@HPow.hPow ℝ ℝ ℝ _ (Param.L u.base) 0.15)) :) (@rfl ℝ ((day c w).depth))
     let qq18 : ℝ := Nat.cast (Param.r u.base)
     let qq19 := Real.log qq18
     let qq20 := HeckeWeil.Money.NormLemma.qp 99 0 * qq19
     let qq21 := HeckeWeil.Money.scale 1 qq20
     let qq22 := HeckeWeil.Money.scale 100 qq19
     let qq23 : ℝ := Nat.cast u.base.t
     let qq24 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq23)
     let qq25 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * qq23
     let qq29 := qq20 ^ HeckeWeil.Money.NormLemma.qp 0 4
     let qq31 := qq29⁻¹
     let qq32 := Real.log (qq31 * qq8)
     let qq33 := Real.log qq31
     let qq34 := Real.log qq8
     let qq36 := qq14 ^ 2
     let qq37 := Real.log qq36
     let qq39 := qq36 * ParamV.P u
     let qq40 := Real.log qq39
     let qq41 := Real.log (ParamV.P u)
     let qq43 := Real.log qq9
     let qq48 := Real.log qq23
     let qq56 := qq20 ^ HeckeWeil.Money.NormLemma.qp 2 19
     let qq57 := qq56⁻¹
     let qq58 := qq57 * qq9
     let qq62 := Real.log qq29
     let qq65 := Real.log qq57
     let qq66 := Real.log qq56
     let qq69 := HeckeWeil.Money.scale 819200000 qq43 + HeckeWeil.Money.scale 819200000 qq34
     let qq70 := HeckeWeil.Money.scale 819200000 qq65 + qq69
     let qq71 := Real.log qq20
     let qq72 := HeckeWeil.Money.scale 163840000 qq71
     have qq73 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 819200000 819200000 qq66)
     have qq74 := HeckeWeil.Money.payLeft _ _ _ qq70 _ (HeckeWeil.Money.payRight _ _ _ qq72 _ qq73)
     let qq75 := HeckeWeil.Money.scale 819200000 qq41 + HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     let qq76 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + qq75
     let qq77 := HeckeWeil.Money.scale 40960000 (Real.log qq19)
     let qq78 := HeckeWeil.Money.scale 81920000 (Real.log 1) + qq77
     let qq79 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq78
     let qq80 := qq76 + qq79
     let qq81 := Real.log qq58
     let qq82 := HeckeWeil.Money.scale 819200000 qq81
     let qq83 := HeckeWeil.Money.scale 819200000 qq37
     let qq84 := qq82 + (qq83 + HeckeWeil.Money.scale 819200000 qq40)
     let qq85 := HeckeWeil.Money.scale 819200000 qq62
     let qq86 := HeckeWeil.Money.scale 819200000 qq33
     let qq87 := HeckeWeil.Money.scale 819200000 qq32
     let qq88 := qq85 + (qq86 + qq87)
     let qq89 := qq84 + qq88
     let qq90 := Real.log qq25
     let qq91 := HeckeWeil.Money.scale 40960000 qq90 + HeckeWeil.Money.scale 40960000 qq48
     let qq92 := HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq91
     let qq93 := qq92 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let qq94 := qq89 + qq93
     have qq95 := HeckeWeil.Money.payLeft _ _ _ qq94 _ (HeckeWeil.Money.payRight _ _ _ qq80 _ qq74)
     let qq96 := HeckeWeil.Money.scale 1638400000 qq66
     have qq97 := HeckeWeil.Money.payRight _ _ _ (qq72 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq96)) _ (@HeckeWeil.Money.payLeft 819200000 _ _ qq69 qq65
       (@HeckeWeil.Money.payLeaf 819200000 819200000 qq65))
     have qq98 := HeckeWeil.Money.payLeft _ _ _ qq94 _ (HeckeWeil.Money.payRight _ _ _ qq80 _ qq97)
     have qq100 := HeckeWeil.Money.payRight _ _ _ qq84 _ (@HeckeWeil.Money.payRight 819200000 _ _ qq85 qq33 (@HeckeWeil.Money.payLeft 819200000 _ qq86 qq87 qq33 (@HeckeWeil.Money.payLeaf 0 819200000 qq33)))
     let qq101 := HeckeWeil.Money.scale 1638400000 qq65
     let qq102 := qq101 + qq69
     let qq103 := qq72 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq96) + qq102
     let qq104 := qq80 + qq103
     have qq105 := HeckeWeil.Money.payRight _ _ _ qq104 _ (HeckeWeil.Money.payLeft _ _ _ qq93 _ qq100)
     have qq106 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq33 + qq87) _ (HeckeWeil.Money.payLeaf 0 819200000 qq62)
     have qq107 := HeckeWeil.Money.payLeft _ _ _ qq93 _ (HeckeWeil.Money.payRight _ _ _ qq84 _ qq106)
     have qq108 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq104 _ qq107)
     have qq110 := HeckeWeil.Money.payLeft _ _ _ qq103 _ (@HeckeWeil.Money.payLeft 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ qq76 qq79 _
       (@HeckeWeil.Money.payLeft 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ qq75 _
       (@HeckeWeil.Money.payLeaf 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
     let qq111 := HeckeWeil.Money.scale 0 qq62
     let qq112 := qq111 + (HeckeWeil.Money.scale 0 qq33 + qq87)
     let qq113 := qq84 + qq112
     let qq114 := qq113 + qq93
     let qq115 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + qq75
     let qq116 := qq115 + qq79 + qq103
     let qq117 := qq116 + qq114
     have qq118 := HeckeWeil.Money.payScale 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq117 (qq104 + qq114) 1 (HeckeWeil.Money.payLeft _ _ _ qq114 _ qq110)
     have qq119 := HeckeWeil.Money.payLeaf 40960000 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have qq120 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 819200000 qq41) _ qq119
     have qq121 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1) _ qq120
     have qq122 := HeckeWeil.Money.payLeft _ _ _ qq103 _ (HeckeWeil.Money.payLeft _ _ _ qq79 _ qq121)
     have qq123 := HeckeWeil.Money.payScale 40960000 1 qq117
       (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 819200000 qq41 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + qq79 + qq103 + qq114)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq114 _ qq122)
     have qq125 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have qq126 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq125
     have qq127 := HeckeWeil.Money.payRight _ _ _ qq113 _ (HeckeWeil.Money.payRight _ _ _ qq92 _ qq126)
     have qq129 := HeckeWeil.Money.payLeaf 81920000 81920000 (Real.log 1)
     have qq130 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq77 _ qq129)
     have qq131 := HeckeWeil.Money.payLeft _ _ _ qq103 _ (HeckeWeil.Money.payRight _ _ _ qq115 _ qq130)
     have qq132 := HeckeWeil.Money.payLeft _ _ _ (qq113 + (qq92 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ qq131
     have qq136 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have qq137 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq136
     have qq138 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq137
     have qq139 := HeckeWeil.Money.payRight _ _ _ qq113 _ (HeckeWeil.Money.payRight _ _ _ qq92 _ qq138)
     let qq140 := qq115 + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 163840000 (Real.log 1) + qq77))
     let qq141 := qq140 + qq103
     let qq142 := qq113 + (qq92 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq143 := HeckeWeil.Money.payScale 40960000 1 (qq141 + qq142) (qq141 + (qq113 + (qq92 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq141 _ qq139)
     have qq144 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have qq145 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq144
     have qq146 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq145
     have qq147 := HeckeWeil.Money.payRight _ _ _ qq113 _ (HeckeWeil.Money.payRight _ _ _ qq92 _ qq146)
     have qq148 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq143 (HeckeWeil.Money.payRight _ _ _ qq141 _ qq147)
     have qq149 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have qq150 := HeckeWeil.Money.payRight _ _ _ qq72 _ (HeckeWeil.Money.payLeft _ _ _ qq96 _ qq149)
     have qq151 := HeckeWeil.Money.payRight _ _ _ qq140 _ (HeckeWeil.Money.payLeft _ _ _ qq102 _ qq150)
     let qq153 := qq72 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq96)
     let qq154 := qq153 + qq102
     have qq155 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let qq156 := HeckeWeil.Money.scale 122880000 (Real.log 1) + qq77
     have qq157 := HeckeWeil.Money.payRight _ _ _ qq115 _ (HeckeWeil.Money.payLeft _ _ _ qq156 _ qq155)
     have qq158 := HeckeWeil.Money.payLeft _ _ _ qq142 _ (HeckeWeil.Money.payLeft _ _ _ qq154 _ qq157)
     let qq159 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq156
     let qq160 := qq115 + qq159
     let qq161 := qq160 + qq154
     have qq162 := HeckeWeil.Money.payScale 40960000 2 (qq161 + qq142) (qq115 + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + qq156) + qq154 + qq142) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq158
     have qq163 := HeckeWeil.Money.payLeaf 122880000 40960000 (Real.log 1)
     have qq164 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq77 _ qq163)
     have qq165 := HeckeWeil.Money.payLeft _ _ _ qq154 _ (HeckeWeil.Money.payRight _ _ _ qq115 _ qq164)
     have qq166 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq162 (HeckeWeil.Money.payLeft _ _ _ qq142 _ qq165)
     have qq167 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ qq144
     have qq168 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq167
     have qq169 := HeckeWeil.Money.payRight _ _ _ qq113 _ (HeckeWeil.Money.payRight _ _ _ qq92 _ qq168)
     have qq171 := HeckeWeil.Money.payRight _ _ _ qq153 _ (@HeckeWeil.Money.payRight 819200000 _ qq69 qq101 qq34 (@HeckeWeil.Money.payRight 819200000 _ _ _ qq34 (@HeckeWeil.Money.payLeaf 0 819200000 qq34)))
     let qq172 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 0 qq41 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + qq159
     let qq173 := qq92 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let qq174 := qq113 + qq173
     have qq175 := HeckeWeil.Money.payLeft _ _ _ qq174 _ (HeckeWeil.Money.payRight _ _ _ qq172 _ qq171)
     have qq176 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
       (HeckeWeil.Money.payLeaf 0 819200000 qq41)
     have qq177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1) _ qq176
     have qq178 := HeckeWeil.Money.payLeft _ _ _ qq154 _ (HeckeWeil.Money.payLeft _ _ _ qq159 _ qq177)
     have qq179 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq175 (HeckeWeil.Money.payLeft _ _ _ qq174 _ qq178)
     have qq180 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq34) _ (HeckeWeil.Money.payLeaf 819200000 819200000 qq43)
     have qq181 := HeckeWeil.Money.payRight _ _ _ qq153 _ (HeckeWeil.Money.payRight _ _ _ qq101 _ qq180)
     have qq182 := HeckeWeil.Money.payLeft _ _ _ qq174 _ (HeckeWeil.Money.payRight _ _ _ qq172 _ qq181)
     have qq185 := HeckeWeil.Money.payLeft _ _ _ qq112 _ (@HeckeWeil.Money.payRight 819200000 _ _ qq82 qq40 (@HeckeWeil.Money.payRight 819200000 _ _ qq83 qq40 (@HeckeWeil.Money.payLeaf 0 819200000 qq40)))
     let qq186 := HeckeWeil.Money.scale 1638400000 qq43
     let qq187 := qq153 + (qq101 + (qq186 + HeckeWeil.Money.scale 0 qq34))
     let qq188 := qq172 + qq187
     have qq189 := HeckeWeil.Money.payRight _ _ _ qq188 _ (HeckeWeil.Money.payLeft _ _ _ qq173 _ qq185)
     let qq190 := HeckeWeil.Money.scale 0 qq40
     have qq191 := HeckeWeil.Money.payLeft _ _ _ qq190 _ (HeckeWeil.Money.payLeaf 819200000 819200000 qq37)
     have qq192 := HeckeWeil.Money.payLeft _ _ _ qq112 _ (HeckeWeil.Money.payRight _ _ _ qq82 _ qq191)
     have qq193 := HeckeWeil.Money.payRight _ _ _ qq188 _ (HeckeWeil.Money.payLeft _ _ _ qq173 _ qq192)
     have qq194 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq193 (@HeckeWeil.Money.payLeft 819200000 qq188 _ _ qq41 (@HeckeWeil.Money.payLeft 819200000 qq172 qq160 qq187 qq41 (HeckeWeil.Money.payLeft _ _ _ qq159 _ qq177)))
     let qq196 := HeckeWeil.Money.scale 1638400000 qq37 + qq190
     let qq197 := qq82 + qq196
     have qq198 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq33) _ (HeckeWeil.Money.payLeaf 0 819200000 qq32)
     have qq199 := HeckeWeil.Money.payRight _ _ _ qq197 _ (HeckeWeil.Money.payRight _ _ _ qq111 _ qq198)
     let qq200 := qq160 + qq187
     have qq201 := HeckeWeil.Money.payRight _ _ _ qq200 _ (HeckeWeil.Money.payLeft _ _ _ qq173 _ qq199)
     have qq202 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq32) _ (HeckeWeil.Money.payLeaf 0 819200000 qq33)
     have qq203 := HeckeWeil.Money.payRight _ _ _ qq197 _ (HeckeWeil.Money.payRight _ _ _ qq111 _ qq202)
     have qq204 := HeckeWeil.Money.payRight _ _ _ qq200 _ (HeckeWeil.Money.payLeft _ _ _ qq173 _ qq203)
     have qq205 := HeckeWeil.Money.payRight _ _ _ qq153 _ (@HeckeWeil.Money.payRight 819200000 _ _ qq101 qq34 (@HeckeWeil.Money.payRight 819200000 _ _ qq186 qq34 (@HeckeWeil.Money.payLeaf 0 819200000 qq34)))
     let qq206 := qq86 + HeckeWeil.Money.scale 0 qq32
     let qq207 := qq197 + (qq111 + qq206) + qq173
     have qq208 := HeckeWeil.Money.payLeft _ _ _ qq207 _ (HeckeWeil.Money.payRight _ _ _ qq160 _ qq205)
     let qq210 := qq101 + (qq186 + HeckeWeil.Money.scale 819200000 qq34)
     have qq211 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 819200000 819200000 qq66)
     have qq212 := HeckeWeil.Money.payLeft _ _ _ qq210 _ (HeckeWeil.Money.payRight _ _ _ qq72 _ qq211)
     have qq213 := HeckeWeil.Money.payLeft _ _ _ qq207 _ (HeckeWeil.Money.payRight _ _ _ qq160 _ qq212)
     let qq214 := HeckeWeil.Money.scale 819200000 qq66
     let qq215 := HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq214
     let qq216 := qq160 + (qq72 + qq215 + qq210) + qq207
     have qq217 := HeckeWeil.Money.payScale 40960000 20 qq216 (qq160 + (qq153 + qq210) + qq207) qq66 qq213
     have qq218 := HeckeWeil.Money.payRight _ _ _ qq160 _ (@HeckeWeil.Money.payLeft 122880000 _ _ qq210 qq71 (@HeckeWeil.Money.payLeft 122880000 qq72 _ qq215 qq71 (@HeckeWeil.Money.payLeaf 163840000 122880000 qq71)))
     let qq219 := qq160 + (HeckeWeil.Money.scale 286720000 qq71 + qq215 + qq210) + qq207
     have qq220 := HeckeWeil.Money.payScale 40960000 3 qq216 qq219 qq71 (HeckeWeil.Money.payLeft _ _ _ qq207 _ qq218)
     have qq224 := HeckeWeil.Money.payRight _ _ _ qq160 _ (@HeckeWeil.Money.payLeft 163840000 _ _ qq210 qq71 (@HeckeWeil.Money.payLeft 163840000 _ _ qq215 qq71 (@HeckeWeil.Money.payLeaf 122880000 163840000 qq71)))
     let qq225 := HeckeWeil.Money.scale 122880000 qq71 + qq215 + qq210
     let qq226 := qq160 + qq225
     let qq227 := qq226 + qq207
     have qq228 := HeckeWeil.Money.payScale 163840000 1 qq227 qq219 qq71 (HeckeWeil.Money.payLeft _ _ _ qq207 _ qq224)
     have qq229 := HeckeWeil.Money.payRight _ _ _ qq226 _ (@HeckeWeil.Money.payLeft 819200000 _ _ qq173 qq62 (@HeckeWeil.Money.payRight 819200000 _ _ qq197 qq62 (@HeckeWeil.Money.payLeft 819200000 qq111 qq85 qq206 qq62
       (HeckeWeil.Money.payLeaf 0 819200000 qq62))))
     let qq230 := qq85 + qq206
     let qq231 := qq197 + qq230 + qq173
     have qq232 := HeckeWeil.Money.payScale 163840000 5 qq227 (qq226 + qq231) qq62 qq229
     let qq234 := HeckeWeil.Money.scale 122880000 (Real.log 1) + HeckeWeil.Money.scale 0 (Real.log qq19)
     let qq235 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq234
     let qq236 := qq115 + qq235
     have qq237 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 qq71) _ (HeckeWeil.Money.payLeft _ _ _ qq214 _ qq149)
     have qq238 := HeckeWeil.Money.payRight _ _ _ qq236 _ (HeckeWeil.Money.payLeft _ _ _ qq210 _ qq237)
     have qq239 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log qq19)
     have qq240 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ qq239
     have qq241 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq240
     have qq242 := HeckeWeil.Money.payLeft _ _ _ qq225 _ (HeckeWeil.Money.payRight _ _ _ qq115 _ qq241)
     have qq243 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq231 _ qq238) (HeckeWeil.Money.payLeft _ _ _ qq231 _ qq242)
     have qq244 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq214) _ (HeckeWeil.Money.payLeaf 122880000 40960000 qq71)
     have qq245 := HeckeWeil.Money.payRight _ _ _ qq236 _ (HeckeWeil.Money.payLeft _ _ _ qq210 _ qq244)
     have qq252 := fun (qq246 : 0 < qq29) (qq247 : 0 < HeckeWeil.Money.NormLemma.qp 0 4) (qq248 : 0 ≤ qq20) => have qq251 := (fun (qq249 : qq20 ≤ 0) => have qq250 := (HeckeWeil.Money.DB.rpZeroPos _ _ qq247 qq248 qq249 :);
       (HeckeWeil.Money.absurdLe _ _ qq250 qq246 :) :); (HeckeWeil.Money.refuteLe _ _ qq251 :)
     let qq256 := qq72 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + qq214)
     have qq257 := HeckeWeil.Money.payRight _ _ _ qq256 _ (@HeckeWeil.Money.payLeft 819200000 _ qq101 qq69 qq65 (@HeckeWeil.Money.payLeaf 819200000 819200000 qq65))
     have qq258 := HeckeWeil.Money.payLeft _ _ _ qq231 _ (HeckeWeil.Money.payRight _ _ _ qq236 _ qq257)
     have qq259 := HeckeWeil.Money.payRight _ _ _ qq256 _ (@HeckeWeil.Money.payRight 819200000 qq69 _ qq101 qq43 (@HeckeWeil.Money.payLeft 819200000 _ qq186 _ qq43 (HeckeWeil.Money.payLeaf 819200000 819200000 qq43)))
     have qq260 := HeckeWeil.Money.payLeft _ _ _ qq231 _ (HeckeWeil.Money.payRight _ _ _ qq236 _ qq259)
     have qq261 := HeckeWeil.Money.payLeft _ _ _ qq173 _ (@HeckeWeil.Money.payLeft 819200000 qq197 _ qq230 qq81 (@HeckeWeil.Money.payLeft 819200000 qq82 _ qq196 qq81 (@HeckeWeil.Money.payLeaf 819200000 819200000 qq81)))
     let qq262 := qq256 + qq70
     let qq263 := qq236 + qq262
     let qq269 := HeckeWeil.Money.scale 1638400000 qq81
     let qq270 := qq269 + qq196 + qq230
     have qq271 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have qq272 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 qq90 + HeckeWeil.Money.scale 0 qq48) _ qq271
     have qq273 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq272
     have qq274 := HeckeWeil.Money.payRight _ _ _ qq263 _ (HeckeWeil.Money.payRight _ _ _ qq270 _ qq273)
     have qq275 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 qq90) _ (HeckeWeil.Money.payLeaf 0 40960000 qq48)
     have qq276 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq275
     have qq277 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq276
     have qq278 := HeckeWeil.Money.payRight _ _ _ qq263 _ (HeckeWeil.Money.payRight _ _ _ qq270 _ qq277)
     have qq279 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq48) _ (HeckeWeil.Money.payLeaf 40960000 40960000 qq90)
     have qq280 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq279
     have qq281 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq280
     have qq282 := HeckeWeil.Money.payRight _ _ _ qq263 _ (HeckeWeil.Money.payRight _ _ _ qq270 _ qq281)
     have qq285 := HeckeWeil.Money.payLeft _ _ _ qq262 _ (@HeckeWeil.Money.payLeft 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 _ qq115 qq235 _
       (@HeckeWeil.Money.payLeft 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 _ _ qq75 _
       (@HeckeWeil.Money.payLeaf 0 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 _)))
     let qq286 := HeckeWeil.Money.scale 81920000 qq90
     let qq287 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (qq286 + HeckeWeil.Money.scale 0 qq48)
     let qq288 := qq270 + (qq287 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let qq289 := HeckeWeil.Money.scale 0 1 + qq75
     let qq290 := qq289 + qq235 + qq262 + qq288
     have qq291 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131853572 6931 qq290 (qq263 + qq288) 1 (HeckeWeil.Money.payLeft _ _ _ qq288 _ qq285)
     have qq292 := HeckeWeil.Money.payLeft _ _ _ qq262 _ (@HeckeWeil.Money.payRight 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 qq235 _ qq289 _
       (@HeckeWeil.Money.payLeft 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 _ _ qq234 _
       (@HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 _)))
     let qq293 := qq289 + (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002637071440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq234) + qq262 + qq288
     have qq294 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131853572 10000 qq290 qq293 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ qq288 _ qq292)
     have qq296 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318345510000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq297 := HeckeWeil.Money.payRight _ _ _ qq289 _ (HeckeWeil.Money.payLeft _ _ _ qq234 _ qq296)
     have qq298 := HeckeWeil.Money.payLeft _ _ _ qq288 _ (HeckeWeil.Money.payLeft _ _ _ qq262 _ qq297)
     let qq299 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq234
     let qq300 := qq289 + qq299 + qq262 + qq288
     have qq301 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 10000 qq300 qq293 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq298
     have qq302 := HeckeWeil.Money.payLeaf 0 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1
     have qq303 := HeckeWeil.Money.payLeft _ _ _ qq299 _ (HeckeWeil.Money.payLeft _ _ _ qq75 _ qq302)
     have qq304 := HeckeWeil.Money.payLeft _ _ _ qq288 _ (HeckeWeil.Money.payLeft _ _ _ qq262 _ qq303)
     let qq305 := qq76 + qq299 + qq262 + qq288
     have qq306 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 6932 qq300 qq305 1 qq304
     have qq309 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 190210000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq310 := HeckeWeil.Money.payRight _ _ _ qq76 _ (HeckeWeil.Money.payLeft _ _ _ qq234 _ qq309)
     have qq311 := HeckeWeil.Money.payLeft _ _ _ qq288 _ (HeckeWeil.Money.payLeft _ _ _ qq262 _ qq310)
     let qq312 := qq76 + qq235 + qq262
     let qq313 := qq312 + qq288
     have qq314 := HeckeWeil.Money.payScale 10000 19021 qq313 qq305 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq311
     have qq315 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq136
     have qq316 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq315
     have qq317 := HeckeWeil.Money.payRight _ _ _ qq270 _ (HeckeWeil.Money.payRight _ _ _ qq287 _ qq316)
     have qq318 := HeckeWeil.Money.payScale 10000 4096 qq313 (qq312 + (qq270 + (qq287 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ qq312 _ qq317)
     have qq320 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 40960000 _ _ qq286 qq48 (HeckeWeil.Money.payLeaf 0 40960000 qq48))
     have qq321 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq320
     have qq322 := HeckeWeil.Money.payRight _ _ _ qq312 _ (HeckeWeil.Money.payRight _ _ _ qq270 _ qq321)
     let qq324 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (qq286 + HeckeWeil.Money.scale 40960000 qq48) + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     have qq325 := HeckeWeil.Money.payLeft _ _ _ qq324 _ (@HeckeWeil.Money.payLeft 819200000 _ _ qq230 qq37 (@HeckeWeil.Money.payRight 819200000 _ qq196 qq269 qq37 qq191))
     have qq326 := HeckeWeil.Money.payRight _ _ _ (qq269 + (qq83 + qq190)) _ (@HeckeWeil.Money.payRight 819200000 qq206 _ qq85 qq32 (@HeckeWeil.Money.payRight 819200000 _ qq87 qq86 qq32 (HeckeWeil.Money.payLeaf 0 819200000 qq32)))
     have qq327 := HeckeWeil.Money.payRight _ _ _ qq312 _ (HeckeWeil.Money.payLeft _ _ _ qq324 _ qq326)
     have qq330 := HeckeWeil.Money.payLeft _ _ _ (qq83 + qq190) _ (HeckeWeil.Money.payLeaf 819200000 819200000 qq81)
     have qq331 := HeckeWeil.Money.payLeft _ _ _ qq324 _ (HeckeWeil.Money.payLeft _ _ _ qq88 _ qq330)
     have qq332 := HeckeWeil.Money.payLeft _ _ _ qq88 _ (@HeckeWeil.Money.payRight 819200000 _ _ qq82 qq40 (@HeckeWeil.Money.payRight 819200000 qq190 _ qq83 qq40 (@HeckeWeil.Money.payLeaf 0 819200000 qq40)))
     have qq333 := HeckeWeil.Money.payRight _ _ _ qq312 _ (HeckeWeil.Money.payLeft _ _ _ qq324 _ qq332)
     have qq336 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 qq48) _ (HeckeWeil.Money.payLeaf 40960000 40960000 qq90)
     have qq337 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq336
     have qq338 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ qq337
     have qq339 := HeckeWeil.Money.payRight _ _ _ qq312 _ (HeckeWeil.Money.payRight _ _ _ qq89 _ qq338)
     have qq341 := HeckeWeil.Money.payLeaf 81920000 40960000 (Real.log 1)
     have qq342 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ qq77 _ qq341)
     have qq343 := HeckeWeil.Money.payLeft _ _ _ qq262 _ (HeckeWeil.Money.payRight _ _ _ qq76 _ qq342)
     let qq344 := qq89 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + qq91 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have qq345 := HeckeWeil.Money.payLeft _ _ _ qq344 _ (@HeckeWeil.Money.payLeft 81920000 _ qq80 qq262 _ (@HeckeWeil.Money.payRight 81920000 _ qq79 qq76 _ (@HeckeWeil.Money.payLeft 81920000 _ _ qq78 _ qq155)))
     let qq346 := qq80 + qq262
     have qq347 := HeckeWeil.Money.payScale 40960000 2 (qq76 + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + qq78) + qq262 + qq344) (qq346 + qq344) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) qq345
     have qq348 := HeckeWeil.Money.payRight _ _ _ qq346 _ (@HeckeWeil.Money.payRight 40960000 _ qq93 qq89 _ (@HeckeWeil.Money.payLeft 40960000 _ qq92 _ _ (@HeckeWeil.Money.payLeft 40960000 _ _ qq91 _ qq271)))
     have qq354 := fun (qq17 : qq21 = qq22 → qq24 = qq25 → 0 < qq20 → qq19 ≤ qq24 → 0 < qq25) (qq26 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) (qq27 : qq25 ≤ qq19) (qq28 : 0 < qq29) (qq30 : qq32 = qq33 + qq34) (qq35 : qq37 ≤ qq32) (qq38 : qq40 = qq37 + qq41) (qq42 : qq43 = qq34 + qq41) (qq44 : 0 < qq9) (qq45 : qq19 ≤ qq24)
       (qq46 : qq24 = qq25) (qq47 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq48) (qq49 : HeckeWeil.Money.scale 19021
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (qq50 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (qq51 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       (qq52 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq53 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
       (qq54 : Real.log 1 = 0) (qq55 : qq58 < qq39) (qq59 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (qq60 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (qq61 : qq33 = -qq62) (qq63 : 0 < HeckeWeil.Money.NormLemma.qp 0 4) (qq64 : qq65 = -qq66) (qq67 : qq21 = qq22) => have qq99 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ qq95) qq98
       (@HeckeWeil.Money.flipEq qq65 _ qq64) :); have qq109 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq105 qq108 (@HeckeWeil.Money.weakenEq qq33 _ qq61) :); have qq124 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq118 qq123
       (@HeckeWeil.Money.flipEq _ _ qq60) :); have qq128 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq114 _ qq122) (HeckeWeil.Money.payRight _ _ _ qq116 _ qq127) (@HeckeWeil.Money.flipEq _ _ qq59) :);
       have qq133 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 81920000 _) qq132 (HeckeWeil.Money.flipEq _ _ qq54) :); have qq134 := (HeckeWeil.Money.stepLL _ _ _ qq124 (HeckeWeil.Money.stepLL _ _ _ qq128 qq133) :);
       have qq135 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq99 qq109) qq134 :); have qq152 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq148 (HeckeWeil.Money.payLeft _ _ _ qq142 _ qq151)
       (@HeckeWeil.Money.flipEq _ _ qq51) :); have qq170 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq166 (HeckeWeil.Money.payRight _ _ _ qq161 _ qq169) (@HeckeWeil.Money.flipEq _ _ qq50) :);
       have qq183 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq179 qq182 (@HeckeWeil.Money.flipEq qq43 _ qq42) :); have qq184 := (HeckeWeil.Money.stepLL _ _ _ qq152 (HeckeWeil.Money.stepLL _ _ _ qq170 qq183) :);
       have qq195 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq189 qq194 (@HeckeWeil.Money.weakenEq qq40 _ qq38) :); have qq209 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq201 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq204 qq208)
       (@HeckeWeil.Money.weakenEq qq32 _ qq30) :); have qq295 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq291 qq294 qq53 :); have qq307 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq301 qq306 qq52 :);
       have qq319 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq314 qq318 qq49 :); have qq323 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40960000 _ _ qq312 _ (@HeckeWeil.Money.payRight 40960000 _ _ qq270 _
       (@HeckeWeil.Money.payRight 40960000 _ _ qq287 _ qq126))) qq322 qq47 :); have qq328 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq312 _ qq325) qq327 qq35 :); have qq329 := (HeckeWeil.Money.stepLL _ _ _ qq319
       (HeckeWeil.Money.stepLL _ _ _ qq323 qq328) :); have qq349 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq344 _ qq343) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq347 qq348) qq26 :); have qq353 := (fun
       (qq68 : 0 ≤ qq20) => have qq221 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq217 qq220 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ qq20 2 19 qq68)) :); have qq222 := (HeckeWeil.Money.stepLL _ _ _ qq195
       (HeckeWeil.Money.stepLL _ _ _ qq209 qq221) :); have qq223 := (HeckeWeil.Money.stepLL _ _ _ qq135 (HeckeWeil.Money.stepLL _ _ _ qq184 qq222) :); have qq233 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq228 qq232 (@HeckeWeil.Money.flipEq _ _
       (@HeckeWeil.Money.DB.rpQ qq20 0 4 qq68)) :); have qq253 := (HeckeWeil.Money.protectCut _ qq252 qq28 qq63 qq68 :); have qq254 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq253) :);
       have qq255 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq243 (HeckeWeil.Money.payLeft _ _ _ qq231 _ qq245) qq254 :); have qq264 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 2 19) qq253 :);
       have qq265 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq56) qq264 :); have qq266 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq265 qq44) :); have qq267 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq258 qq260) (HeckeWeil.Money.payRight _ _ _ qq263 _ qq261) (HeckeWeil.Money.flipEq _ _ qq266) :); have qq268 := (HeckeWeil.Money.stepLL _ _ _ qq233 (HeckeWeil.Money.stepLL _ _ _ qq255 qq267) :);
       have qq283 := (HeckeWeil.Money.DB.mulLogP _ _ (qq17 qq67 qq46 qq253 qq45) :); have qq284 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq274 qq278) qq282 (HeckeWeil.Money.flipEq _ _ qq283) :);
       have qq308 := (HeckeWeil.Money.stepLT _ _ _ qq284 (HeckeWeil.Money.stepTT _ _ _ qq295 qq307) :); have qq334 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.DB.mulPP _ _ qq265 qq44) qq55 :);
       have qq335 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq312 _ qq331) qq333 qq334 :); have qq340 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq339 (@HeckeWeil.Money.payLeft 40960000 qq312 _ _ _
       (@HeckeWeil.Money.payLeft 40960000 _ _ qq262 _ (@HeckeWeil.Money.payRight 40960000 qq235 qq159 qq76 _ qq241))) (@HeckeWeil.Money.Bridge.cmpLe _ qq25 qq90 (@HeckeWeil.Money.Bridge.right qq25) _ qq19 _
       (@HeckeWeil.Money.Bridge.right qq19) (qq17 qq67 qq46 qq253 qq45) qq27) :); have qq350 := (HeckeWeil.Money.stepTL _ _ _ qq335 (HeckeWeil.Money.stepLL _ _ _ qq340 qq349) :); have qq351 := (HeckeWeil.Money.stepTT _ _ _
       (HeckeWeil.Money.stepLT _ _ _ qq268 qq308) (HeckeWeil.Money.stepLT _ _ _ qq329 qq350) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq223 qq351) :) :); (HeckeWeil.Money.refuteLe _ _ qq353 :)
     let qq360 := HeckeWeil.Money.scale 0 qq20
     let qq361 := HeckeWeil.Money.scale 100 qq25 + HeckeWeil.Money.scale 100 qq24
     let qq362 := qq22 + qq360 + qq361
     have qq363 := HeckeWeil.Money.payScale 1 1 qq362 (qq22 + qq21 + qq361) qq20 (@HeckeWeil.Money.payLeft 1 _ _ _ qq20 (@HeckeWeil.Money.payRight 1 _ qq21 qq22 qq20 (@HeckeWeil.Money.payLeaf 0 1 qq20)))
     have qq364 := HeckeWeil.Money.payScale 1 100 qq362 (HeckeWeil.Money.scale 200 qq19 + qq360 + qq361) qq19 (@HeckeWeil.Money.payLeft 100 _ _ qq361 qq19 (@HeckeWeil.Money.payLeft 100 qq22 _ qq360 qq19
       (@HeckeWeil.Money.payLeaf 100 100 qq19)))
     have qq366 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 qq25) _ (HeckeWeil.Money.payLeaf 0 100 qq24)
     have qq367 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq19 + qq360) _ qq366
     have qq368 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 qq24) _ (HeckeWeil.Money.payLeaf 100 100 qq25)
     have qq369 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq19 + qq360) _ qq368
     have qq371 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 qq19 + qq360 + (HeckeWeil.Money.scale 200 qq25 + HeckeWeil.Money.scale 0 qq24))
     have qq372 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 qq19) _ (HeckeWeil.Money.payLeaf 0 1 qq20)
     have qq373 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 qq25 + HeckeWeil.Money.scale 0 qq24) _ qq372
     have qq379 := fun (qq355 : qq21 = qq22) (qq356 : qq24 = qq25) (qq357 : 0 < qq20) (qq358 : qq19 ≤ qq24) => have qq365 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq363 qq364 (HeckeWeil.Money.weakenEq _ _ qq355) :);
       have qq370 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq367 qq369 (HeckeWeil.Money.weakenEq _ _ qq356) :); have qq374 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq371 qq373 qq357 :); have qq375 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (@HeckeWeil.Money.payLeft 100 _ _ _ qq19 (@HeckeWeil.Money.payLeft 100 qq22 _ qq21 qq19 (@HeckeWeil.Money.payLeaf 100 100 qq19))) (@HeckeWeil.Money.payRight 100 _ qq361 _ qq24 qq366) qq358 :); have qq378 := (fun (qq359 : qq25 ≤ 0) =>
       have qq376 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ qq25 _ (@HeckeWeil.Money.payRight 100 _ _ _ qq25 qq368) (@HeckeWeil.Money.payZero 100 _) qq359) qq375 :); have qq377 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.stepLL _ _ _ qq365 qq370) (HeckeWeil.Money.stepTL _ _ _ qq374 qq376) :); (HeckeWeil.Money.crash _ qq377 :) :); (HeckeWeil.Money.refuteLe _ _ qq378 :)
     have qq380 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq386 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
     have qq390 := fun (qq381 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq382 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq384 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) qq381 :);
       have qq385 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
       (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) qq382 :); have qq389 := (fun (qq383 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
       have qq387 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) qq386 qq383 :);
       have qq388 := (HeckeWeil.Money.stepTT _ _ _ qq384 (HeckeWeil.Money.stepTT _ _ _ qq385 qq387) :); (HeckeWeil.Money.crash _ qq388 :) :); (HeckeWeil.Money.refuteLt _ _ qq389 :)
     have qq391 := HeckeWeil.Money.protectCut _ qq390 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have qq392 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq380 2) HeckeWeil.Money.DB.onePos qq391
     have qq396 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 qq24) _ (HeckeWeil.Money.payLeaf 0 1 qq25)
     have qq397 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq19) _ qq396
     have qq398 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq25) _ (HeckeWeil.Money.payLeaf 1 1 qq24)
     have qq399 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 qq19) _ qq398
     have qq404 := fun (qq393 : qq24 = qq25) (qq394 : qq24 ≤ qq19) => have qq400 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq397 qq399 (HeckeWeil.Money.flipEq _ _ qq393) :); have qq403 := (fun (qq395 : qq19 < qq25) =>
       have qq401 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ qq24 qq19 qq399 (@HeckeWeil.Money.payLeft 1 _ _ _ qq19 (@HeckeWeil.Money.payLeaf 1 1 qq19)) qq394) (@HeckeWeil.Money.payLt 0 _ _ _ qq19 qq25
       (@HeckeWeil.Money.payLeft 1 _ _ _ qq19 (@HeckeWeil.Money.payLeaf 1 1 qq19)) qq397 qq395) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq400 qq401) :) :); (HeckeWeil.Money.refuteLt _ _ qq403 :)
     have qq405 := HeckeWeil.Money.NormLemma.ticomm qq23 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have qq406 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq407 := HeckeWeil.Money.DB.rpPos _ qq23 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have qq408 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ qq23 qq23
       (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr qq23)))
     have qq409 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq18) qq408
     have qq410 := HeckeWeil.Money.Translate.yes _ _ qq409 (Param.r_eq u.base)
     have qq411 := HeckeWeil.Money.DB.logPosLe _ _ qq407 (HeckeWeil.Money.flipEq _ _ qq410)
     have qq412 := HeckeWeil.Money.protectCut _ qq404 (HeckeWeil.Money.DB.rpLog _ _ _ qq405 qq406) qq411
     have qq419 := fun (qq415 : qq20 ≤ 0) => have qq418 := (fun (qq416 : 0 < qq19) => have qq417 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 qq19) qq416 :); (HeckeWeil.Money.absurdLt _ _ qq417 qq415 :) :);
       (HeckeWeil.Money.refuteLt _ _ qq418 :)
     have qq422 := fun (qq413 : 0 < qq19) => have qq421 := (fun (qq414 : qq20 ≤ 0) => HeckeWeil.Money.badPair _ _ qq413 (HeckeWeil.Money.protectCut _ qq419 qq414) :); (HeckeWeil.Money.refuteLe _ _ qq421 :)
     have qq423 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq424 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have qq425 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq424
     have qq426 := HeckeWeil.Money.NormLemma.tr _ _ _ qq425 (@HeckeWeil.Money.NormLemma.ti1' _)
     have qq427 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq426
     have qq428 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ qq427) (HeckeWeil.Money.NormLemma.rr qq23)
     have qq429 := HeckeWeil.Money.Translate.yes _ _ qq428 (Param.t_big u.base)
     have qq430 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) qq429
     have qq431 := HeckeWeil.Money.DB.mulPP _ _ (@HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq380 2) HeckeWeil.Money.DB.onePos qq391) qq430
     have qq432 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right qq25) _ _ _ (HeckeWeil.Money.Bridge.right qq19) qq431 qq412
     have qq433 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 4) (HeckeWeil.Money.protectCut _ qq422 qq432)
     have qq434 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq29) qq433
     have qq435 := HeckeWeil.Money.DB.mulPP _ _ qq434 (scale_pos c.q)
     have qq441 := fun (qq436 : 0 < qq39) (qq437 : 0 ≤ ParamV.P u) => have qq440 := (fun (qq438 : qq36 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ qq438 qq437) qq436 :); (HeckeWeil.Money.refuteLe _ _ qq440 :)
     have qq442 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 2 19) (HeckeWeil.Money.protectCut _ qq422 qq432)
     have qq443 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq56) qq442
     have qq444 := HeckeWeil.Money.stepTL _ _ _ qq407 (HeckeWeil.Money.flipEq _ _ qq410)
     have qq445 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq18 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
       (@HeckeWeil.Money.NormLemma.co₂ _ qq18 qq18 _ _ (HeckeWeil.Money.NormLemma.rr qq18) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat qq18 99))
     have qq446 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq445 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
     have qq447 := HeckeWeil.Money.Translate.yes _ _ qq446 (@And.left _ _ (@ParamV.P_bounds u))
     have qq448 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 qq444) qq447
     have qq449 := HeckeWeil.Money.DB.mulPP _ _ (scale_pos c.q) qq448
     have qq450 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN qq14 2) (@HeckeWeil.Money.NormLemma.tr _ _ qq36 (@HeckeWeil.Money.NormLemma.co₂ _ qq14 qq14 _ _ (@HeckeWeil.Money.NormLemma.rr qq14)
       (@HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat qq14 1))
     have qq451 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) qq450
     have qq452 := HeckeWeil.Money.NormLemma.ticomm (ParamV.P u) qq36
     have qq453 := HeckeWeil.Money.Translate.rdiv (Nat.cast 15) ((10 ^ 2 : ℝ) :)
     have qq454 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have qq455 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
     have qq456 := HeckeWeil.Money.NormLemma.tr _ _ _ qq455 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
     have qq457 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ qq454 qq456)
     have qq458 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq457) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
     have qq459 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 14) qq458
     have qq460 := HeckeWeil.Money.NormLemma.qp_mul 14 0 0 99 2 19 rfl
     have qq461 := HeckeWeil.Money.NormLemma.tr _ _ _ qq453 (HeckeWeil.Money.NormLemma.tr _ _ _ qq459 qq460)
     have qq462 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 15 2) qq461
     have qq463 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq20 (@HeckeWeil.Money.NormLemma.co₂ _ qq19 qq19 _ _ (@HeckeWeil.Money.NormLemma.rr qq19) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm qq19 _)) qq462
     have qq464 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq9) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq463)
     have qq465 := HeckeWeil.Money.NormLemma.tr _ _ _ qq464 (HeckeWeil.Money.NormLemma.ticomm qq9 qq57)
     have qq466 := HeckeWeil.Money.Translate.rdiv qq9 (@HPow.hPow ℝ ℝ ℝ _ (Param.L u.base) 0.15)
     have qq467 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ qq9 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (qq19 * 100) 0.15))) _ qq466 qq465
     have qq468 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq451 qq452) qq467
     have qq471 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN qq18 50) qq447
     have qq472 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.tr _ _ qq36 (@HeckeWeil.Money.NormLemma.co₂ _ qq14 qq14 _ _ (@HeckeWeil.Money.NormLemma.rr qq14)
       (HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat qq14 1))
     have qq473 := HeckeWeil.Money.Translate.rdiv (Nat.cast 2) ((10 ^ 1 : ℝ) :)
     have qq474 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
     have qq475 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
     have qq476 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
     have qq477 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ qq475 qq476
     have qq478 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ qq474 qq477)
     have qq479 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq478) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
     have qq480 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) qq479
     have qq481 := HeckeWeil.Money.NormLemma.tr _ _ _ qq480 (HeckeWeil.Money.NormLemma.qp_mul 1 0 0 9 0 4 rfl)
     have qq482 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 2 1) (HeckeWeil.Money.NormLemma.tr _ _ _ qq473 qq481)
     have qq483 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ qq20 (@HeckeWeil.Money.NormLemma.co₂ _ qq19 qq19 _ _ (@HeckeWeil.Money.NormLemma.rr qq19) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm qq19 _)) qq482
     have qq484 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq8) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq483)
     have qq485 := HeckeWeil.Money.NormLemma.tr _ _ _ qq484 (HeckeWeil.Money.NormLemma.ticomm qq8 qq31)
     have qq486 := HeckeWeil.Money.Translate.rdiv qq8 (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) 0.2)
     have qq487 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ qq8 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (qq19 * 100) 0.2))) _ qq486 qq485
     have qq488 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq472 qq487
     have qq489 := HeckeWeil.Money.Translate.yes _ _ qq488 (@Duo.absorb qqi1 qqi2 _ _ _ m _ seed w a)
     have qq491 := HeckeWeil.Money.DB.logPosLe _ _ qq444 (HeckeWeil.Money.weakenEq _ _ qq410)
     have qq492 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
     have qq493 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have qq495 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ qq422 qq432)
     have qq496 := fun (qq16 : (@Not (@LE.le ℝ _ (ParamV.P u * qq14 ^ 2) (@HDiv.hDiv ℝ ℝ ℝ _ qq9 (@HPow.hPow ℝ ℝ ℝ _ (Param.L u.base) 0.15))) :)) => have qq469 := (HeckeWeil.Money.refuteLe _ _
       (HeckeWeil.Money.Translate.no _ _ qq468 qq16) :); have qq470 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.mulPP _ _ qq443 qq449) (HeckeWeil.Money.relax _ _ qq469) :); have qq490 := (HeckeWeil.Money.DB.logPosLe _ _
       (HeckeWeil.Money.protectCut _ qq441 qq470 qq471) qq489 :); have qq494 := (HeckeWeil.Money.protectCut _ qq354 (HeckeWeil.Money.protectCut _ qq379) qq392 qq412 qq433 (HeckeWeil.Money.DB.mulLogP _ _ qq435) qq490
       (HeckeWeil.Money.DB.mulLogP _ _ qq470) (HeckeWeil.Money.DB.mulLogP _ _ qq449) qq449 qq491 (HeckeWeil.Money.DB.rpLog _ _ _ qq405 qq406) (@HeckeWeil.Money.DB.logPosLe _ qq23 (@Real.exp_pos _) qq429) qq492
       (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one qq469 (@Real.log_exp _) qq493 (Real.log_inv qq29)
       (HeckeWeil.Money.NormLemma.qp_pos 0 4) (Real.log_inv qq56) (HeckeWeil.Money.DB.mulScale 99 0 qq19) :); (HeckeWeil.Money.badPair _ _ qq494 qq495 :)
     have qq497 := Eq.mpr (id qq15) (Classical.byContradiction qq496)
     have qq498 := LE.le.trans (@Board.Eye.dist_sq _ qq1 _ _ _ qq2 qqi2 _ _) qq497
     exact id (id (Eq.mpr (id qq11) qq498)))

end Activation.SceneV

instance [TapeTheory] [FlagTheory.{1}] : PulseTheoryV where
  quiet low _ seed := Activation.SceneV.quiet _ low seed

end OAI.NumberTheory.ShaFiniteness
