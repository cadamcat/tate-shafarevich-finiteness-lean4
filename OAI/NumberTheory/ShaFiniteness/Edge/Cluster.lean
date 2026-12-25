-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Edge.Stars

/-!
# Clusters for thermal packing

The main price moment bound for block sums will survive rounding. For this,
a cluster keeps both the sum of rounded rays and cellwise data for a companion
block of the original, unrounded rays -- preserving the product identity.
The two sums are related by a low-temperature, low-budget moment bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory Ops Filter Topology

/-- Temperature in the original moment estimate (the rest goes to errors). -/
def θ (p : Param) : ℝ := 1 - 2 * δ p

lemma θ_half (p : Param) : 1/2 ≤ θ p := by unfold θ; (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      let q3 : ℝ := Nat.cast (Param.r p)
                                                      let q4 := Real.log q3
                                                      have q5 := HeckeWeil.Money.payLeaf 0 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457664000000 q4
                                                      let q6 := q3 ^ 100
                                                      let q7 := Real.log q6
                                                      let q8 := HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999886282737210526179587492156815414540254576640000 q7
                                                      let q9 : ℝ := Nat.cast p.t
                                                      let q10 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q9
                                                      let q11 := HeckeWeil.Money.scale 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457664000000 q10 + HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962683955078716046219679413799817434395312128
                                                        (Real.log 1)
                                                      have q12 := HeckeWeil.Money.payRight _ _ _ q11 _ (HeckeWeil.Money.payRight _ _ _ q8 _ q5)
                                                      have q13 := HeckeWeil.Money.payRight _ _ _
                                                        (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q12
                                                      let q14 := q6 ^ 3000
                                                      let q15 := Real.log q14
                                                      let q16 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q15
                                                      let q17 := q14⁻¹
                                                      let q18 := Real.log q17
                                                      let q19 := q16 + HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q18
                                                      let q20 := HeckeWeil.Money.NormLemma.qp 1 0 * q17
                                                      let q21 := Real.log q20
                                                      let q22 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q9)
                                                      let q23 := HeckeWeil.Money.scale 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457664000000 q22
                                                      let q24 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q21 + q23
                                                      let q25 := q19 + q24
                                                      let q26 := Real.log q10
                                                      let q27 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q26
                                                      let q28 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q27
                                                      let q29 := Real.log q9
                                                      let q30 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q29
                                                      let q31 := q30 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                      let q32 := q28 + q31
                                                      let q33 := q25 + q32
                                                      let q34 := HeckeWeil.Money.scale 0 q4
                                                      let q35 := q8 + q34
                                                      let q36 := q11 + q35
                                                      let q37 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q36
                                                      let q38 := q8 + HeckeWeil.Money.scale 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457664000000 q4
                                                      let q39 := q11 + q38
                                                      let q40 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q39
                                                      have q41 := HeckeWeil.Money.payScale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999886282737210526179587492156815414540254576640000 100
                                                        (q37 + q33) (q40 + q33) q4 (HeckeWeil.Money.payLeft _ _ _ q33 _ q13)
                                                      have q42 := HeckeWeil.Money.payRight _ _ _
                                                        (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
                                                        (@HeckeWeil.Money.payRight 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999886282737210526179587492156815414540254576640000 q35 _ q11 q7
                                                        (@HeckeWeil.Money.payLeft 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999886282737210526179587492156815414540254576640000 q8 _ q34 q7
                                                        (@HeckeWeil.Money.payLeaf 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999886282737210526179587492156815414540254576640000 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999886282737210526179587492156815414540254576640000 q7)))
                                                      have q43 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q3 100)
                                                      have q44 := HeckeWeil.Money.payLe _ _ _ _ _ _ q41 (HeckeWeil.Money.payLeft _ _ _ q33 _ q42) q43
                                                      have q45 := HeckeWeil.Money.payLeft _ _ _ q32 _
                                                        (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q19 _ q24 q15
                                                        (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q16 _ _ q15
                                                        (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q15)))
                                                      have q46 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q6 3000)
                                                      have q47 := HeckeWeil.Money.payLe _ _ _ _ _ _
                                                        (@HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 3000 _ _ q7
                                                        (HeckeWeil.Money.payLeft _ _ _ q33 _ q42)) (HeckeWeil.Money.payRight _ _ _ q37 _ q45) q46
                                                      have q48 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q18
                                                      have q49 := HeckeWeil.Money.payRight _ _ _
                                                        (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q15) _ q48
                                                      have q50 := HeckeWeil.Money.payLeft _ _ _ q32 _ (HeckeWeil.Money.payLeft _ _ _ q24 _ q49)
                                                      have q51 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q15
                                                      let q52 := HeckeWeil.Money.scale 0 q18
                                                      have q53 := HeckeWeil.Money.payLeft _ _ _ q24 _ (HeckeWeil.Money.payLeft _ _ _ q52 _ q51)
                                                      have q54 := HeckeWeil.Money.payRight _ _ _ q37 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q53)
                                                      have q55 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q37 _ q50) (HeckeWeil.Money.payNeg _ _ _ _ q54) (@HeckeWeil.Money.weakenEq q18 _ (@Real.log_inv q14))
                                                      have q56 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                      have q57 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q56
                                                      let q58 := q16 + q52
                                                      let q59 := q58 + q24
                                                      let q60 := q59 + q32
                                                      have q61 := HeckeWeil.Money.payLeft _ _ _ q60 _ (HeckeWeil.Money.payLeft _ _ _ q36 _ q57)
                                                      let q62 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q36
                                                      let q63 := q62 + q60
                                                      have q64 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q63
                                                        (q37 + q60) 1 q61
                                                      have q65 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                      have q66 := HeckeWeil.Money.payLeft _ _ _
                                                        (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ q65
                                                      have q67 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q66
                                                      have q68 := HeckeWeil.Money.payLeft _ _ _ q60 _ (HeckeWeil.Money.payLeft _ _ _ q36 _ q67)
                                                      have q69 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q63
                                                        (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q36 + q60)
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q68
                                                      have q70 := HeckeWeil.Money.payLe _ _ _ _ _ _ q64 q69 (@HeckeWeil.Money.flipEq _ _
                                                        (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                      have q71 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q44 q47) (HeckeWeil.Money.stepLL _ _ _ q55 q70)
                                                      have q72 := HeckeWeil.Money.payRight _ _ _ q59 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q31 _ q28 _
                                                        (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q30 _
                                                        (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                      have q73 := HeckeWeil.Money.payLe _ _ _ _ _ _ q68 (HeckeWeil.Money.payRight _ _ _ q62 _ q72) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                      have q74 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
                                                        (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962683955078716046219679413799817434395312128 q11 _ q35 _
                                                        (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962683955078716046219679413799817434395312128 _ _ _ _
                                                        (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962683955078716046219679413799817434395312128 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962683955078716046219679413799817434395312128 _)))
                                                      let q75 := q28 + (q30 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                      let q76 := q59 + q75
                                                      have q77 := HeckeWeil.Money.payLe _ _ _ _ _ _
                                                        (@HeckeWeil.Money.payZero 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962683955078716046219679413799817434395312128 _)
                                                        (HeckeWeil.Money.payLeft _ _ _ q76 _ q74) (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                      have q78 := HeckeWeil.Money.payLeaf 0 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457664000000 q10
                                                      have q79 := HeckeWeil.Money.payLeft _ _ _
                                                        (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256
                                                        (Real.log 1)) _ q78
                                                      have q80 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q35 _ q79)
                                                      have q81 := HeckeWeil.Money.payLeft _ _ _ q75 _
                                                        (@HeckeWeil.Money.payRight 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457664000000 q24 _ q58 q22
                                                        (@HeckeWeil.Money.payRight 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457664000000 q23 _ _ q22
                                                        (@HeckeWeil.Money.payLeaf 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457664000000 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457664000000 q22)))
                                                      let q82 := HeckeWeil.Money.scale 0 q10
                                                      let q83 := q82 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256
                                                        (Real.log 1) + q35
                                                      let q84 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q83
                                                      have q85 := HeckeWeil.Money.NormLemma.ticomm q9 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q86 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                      have q87 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q85 q86)
                                                      have q88 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q80) (HeckeWeil.Money.payRight _ _ _ q84 _ q81) q87
                                                      have q89 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q21
                                                      let q90 := HeckeWeil.Money.scale 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000000 q22
                                                      have q91 := HeckeWeil.Money.payRight _ _ _ q58 _ (HeckeWeil.Money.payLeft _ _ _ q90 _ q89)
                                                      have q92 := HeckeWeil.Money.payRight _ _ _ q84 _ (HeckeWeil.Money.payLeft _ _ _ q75 _ q91)
                                                      have q93 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q94 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q93
                                                      have q95 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q94
                                                      let q96 := HeckeWeil.Money.scale 0 q21
                                                      let q97 := q96 + q90
                                                      have q98 := HeckeWeil.Money.payLeft _ _ _ (q58 + q97 + q75) _ (HeckeWeil.Money.payLeft _ _ _ q83 _ q95)
                                                      let q99 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q83
                                                      have q100 := HeckeWeil.Money.payRight _ _ _ q99 _
                                                        (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q75 q18
                                                        (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q58 q19 q97 q18
                                                        (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q52 _ q16 q18 q48)))
                                                      have q101 := HeckeWeil.Money.DB.rpPos _ q9 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                      have q102 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q9)
                                                      have q103 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q102
                                                      have q104 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q103
                                                      have q105 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q104
                                                      have q106 := HeckeWeil.Money.Translate.yes _ _ q105 (Param.r_eq p)
                                                      have q107 := HeckeWeil.Money.stepTL _ _ _ q101 (HeckeWeil.Money.flipEq _ _ q106)
                                                      have q108 := HeckeWeil.Money.DB.evenPos _ 3000 (HeckeWeil.Money.DB.evenPos _ 100 q107)
                                                      have q109 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q14) q108
                                                      have q110 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 q17) q109
                                                      have q111 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q110)
                                                      have q112 := HeckeWeil.Money.payLe _ _ _ _ _ _ q92 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q98 q100) q111
                                                      have q113 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q73 q77) (HeckeWeil.Money.stepLL _ _ _ q88 q112)
                                                      have q114 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                      let q115 := HeckeWeil.Money.scale 0 q29 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                      have q116 := HeckeWeil.Money.payLeft _ _ _ q115 _ (HeckeWeil.Money.payLeft _ _ _ q27 _ q114)
                                                      let q117 := q19 + q97
                                                      have q118 := HeckeWeil.Money.payRight _ _ _ q99 _ (HeckeWeil.Money.payRight _ _ _ q117 _ q116)
                                                      have q119 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q29
                                                      have q120 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q119
                                                      have q121 := HeckeWeil.Money.payRight _ _ _ q117 _ (HeckeWeil.Money.payRight _ _ _ q28 _ q120)
                                                      have q122 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q118 (HeckeWeil.Money.payRight _ _ _ q99 _ q121)
                                                      have q123 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q26
                                                      have q124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q123
                                                      have q125 := HeckeWeil.Money.payRight _ _ _ q117 _ (HeckeWeil.Money.payLeft _ _ _ q115 _ q124)
                                                      have q134 := fun (q126 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q127 : HeckeWeil.Money.scale 10000 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q129 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                        (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                        (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q126 :); have q130 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                        (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                        (@HeckeWeil.Money.payLeaf 0 48045692 _))) q127 :); have q133 := (fun (q128 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q131 := (HeckeWeil.Money.stepTL _ _ _ q130
                                                        (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q128) :);
                                                        (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q129 q131) :) :); (HeckeWeil.Money.refuteLe _ _ q133 :)
                                                      have q135 := HeckeWeil.Money.protectCut _ q134 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                      have q136 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                      have q137 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                        (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                      have q138 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q137
                                                      have q139 := HeckeWeil.Money.NormLemma.tr _ _ _ q138 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                      have q140 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q139
                                                      have q141 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q140) (HeckeWeil.Money.NormLemma.rr q9)
                                                      have q142 := HeckeWeil.Money.Translate.yes _ _ q141 (Param.t_big p)
                                                      have q143 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q142
                                                      have q144 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q135 q143)
                                                      have q145 := HeckeWeil.Money.payLe _ _ _ _ _ _ q122 (HeckeWeil.Money.payRight _ _ _ q99 _ q125) (HeckeWeil.Money.flipEq _ _ q144)
                                                      have q146 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q146
                                                      have q148 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q147
                                                      let q149 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q26
                                                      let q150 := q117 + (q149 + q115)
                                                      have q151 := HeckeWeil.Money.payLeft _ _ _ q150 _ (HeckeWeil.Money.payLeft _ _ _ q83 _ q148)
                                                      let q152 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q83 + q150
                                                      have q153 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q152
                                                        (q99 + q150) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q151
                                                      have q154 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
                                                      have q155 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q154
                                                      have q156 := HeckeWeil.Money.payLeft _ _ _ q150 _ (HeckeWeil.Money.payLeft _ _ _ q83 _ q155)
                                                      let q157 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q83
                                                      have q158 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q152
                                                        (q157 + q150) 1 q156
                                                      have q159 := HeckeWeil.Money.payLt _ _ _ _ _ _ q153 q158 HeckeWeil.Money.LogConst.upper
                                                      have q160 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                      have q161 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q29) _ q160
                                                      have q162 := HeckeWeil.Money.payRight _ _ _ q117 _ (HeckeWeil.Money.payRight _ _ _ q149 _ q161)
                                                      have q163 := HeckeWeil.Money.payRight _ _ _ q157 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q117 q29
                                                        (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q31 q149 q29 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q30 _ q29 q119)))
                                                      have q164 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q157 _ q162) q163 (@HeckeWeil.Money.DB.logPosLe _ q9 (@Real.exp_pos _) q142)
                                                      let q165 := q149 + q31
                                                      have q166 := HeckeWeil.Money.payLeft _ _ _ q165 _
                                                        (@HeckeWeil.Money.payRight 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457664000000 _ q97 q19 q22
                                                        (@HeckeWeil.Money.payRight 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457664000000 q23 q90 q96 q22
                                                        (@HeckeWeil.Money.payLeaf 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457664000000 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457664000000 q22)))
                                                      have q167 := HeckeWeil.Money.DB.logPosLe _ _ q101 (HeckeWeil.Money.flipEq _ _ q106)
                                                      have q168 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q157 _ q166)
                                                        (@HeckeWeil.Money.payLeft 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457664000000 q157 _ _ q4
                                                        (@HeckeWeil.Money.payRight 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457664000000 q83 _ _ q4
                                                        (@HeckeWeil.Money.payRight 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457664000000 q35 q38 _ q4
                                                        (HeckeWeil.Money.payRight _ _ _ q8 _ q5)))) q167
                                                      have q169 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q145 q159) (HeckeWeil.Money.stepLL _ _ _ q164 q168)
                                                      have q170 := HeckeWeil.Money.payLeaf 0 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457663998267 q10
                                                      have q171 := HeckeWeil.Money.payLeft _ _ _
                                                        (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256
                                                        (Real.log 1)) _ q170
                                                      have q172 := HeckeWeil.Money.payRight _ _ _
                                                        (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q38 _ q171)
                                                      let q173 := q19 + (q96 + q23) + q165
                                                      have q174 := HeckeWeil.Money.payLt _ _ _ _ _ _
                                                        (@HeckeWeil.Money.payZero 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457663998267 _)
                                                        (HeckeWeil.Money.payLeft _ _ _ q173 _ q172) (HeckeWeil.Money.DB.mulPP _ _ q135 q143)
                                                      have q175 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963273664420590032576861441994496688705765376 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                        (Real.log 1)
                                                      let q176 := HeckeWeil.Money.scale 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457663998267 q10
                                                      have q177 := HeckeWeil.Money.payLeft _ _ _ q38 _ (HeckeWeil.Money.payRight _ _ _ q176 _ q175)
                                                      have q178 := HeckeWeil.Money.payRight _ _ _
                                                        (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q177
                                                      have q179 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q180 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q179
                                                      have q181 := HeckeWeil.Money.payRight _ _ _
                                                        (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1) _ q180
                                                      let q182 := q176 + HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963273664420590032576861441994496688705765376
                                                        (Real.log 1) + q38
                                                      have q183 := HeckeWeil.Money.payLeft _ _ _ q173 _ (HeckeWeil.Money.payLeft _ _ _ q182 _ q181)
                                                      let q184 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q182
                                                      have q185 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 1
                                                        (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q182 + q173) (q184 + q173) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q183
                                                      have q186 := HeckeWeil.Money.payRight _ _ _ q184 _
                                                        (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q25 q165 q21
                                                        (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q24 q19 q21
                                                        (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q96 _ q23 q21 q89)))
                                                      let q188 := -q20
                                                      let q190 := 1 + q188
                                                      let q194 := HeckeWeil.Money.scale 2 q20
                                                      let q195 := HeckeWeil.Money.scale 2 q188
                                                      let q196 := HeckeWeil.Money.scale 2 q190
                                                      let q197 := q195 + q196
                                                      have q198 := HeckeWeil.Money.payLeft _ _ _ q197 _ (HeckeWeil.Money.payLeaf 2 2 q20)
                                                      have q199 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1 + HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1)) _ q198
                                                      have q200 := HeckeWeil.Money.payLeft _ _ _ q196 _ (HeckeWeil.Money.payLeaf 2 2 q188)
                                                      let q201 := HeckeWeil.Money.scale 4 q20
                                                      have q202 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1 + HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1)) _ (HeckeWeil.Money.payRight _ _ _ q201 _ q200)
                                                      have q204 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 2 _))) q202
                                                      have q205 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1)) _ (@HeckeWeil.Money.payRight 2 q197 _ q201 q190
                                                        (@HeckeWeil.Money.payRight 2 q196 _ q195 q190 (@HeckeWeil.Money.payLeaf 2 2 q190)))
                                                      let q207 := q201 + (q195 + HeckeWeil.Money.scale 4 q190)
                                                      let q208 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 0 1) + q207
                                                      have q209 := HeckeWeil.Money.payScale 1 2 q208 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1) + q207) (HeckeWeil.Money.NormLemma.qp 0 1)
                                                        (@HeckeWeil.Money.payLeft 2 _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 2 _)))
                                                      have q210 := HeckeWeil.Money.payScale 1 1 q208 (HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 0 1) + q207) 1 (@HeckeWeil.Money.payLeft 1 _ _ q207 _
                                                        (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 1 _)))
                                                      have q212 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 0 (HeckeWeil.Money.NormLemma.qp 0 1)) _ (@HeckeWeil.Money.payRight 2 q197 _ q201 q190
                                                        (@HeckeWeil.Money.payRight 2 q196 _ q195 q190 (@HeckeWeil.Money.payLeaf 2 2 q190)))
                                                      let q214 := q194 + q197
                                                      have q215 := HeckeWeil.Money.payScale 1 2 (HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1) + q214)
                                                        (HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1) + (q201 + q197)) q20 (@HeckeWeil.Money.payRight 2 _ _ _ q20 q198)
                                                      have q216 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1)) _ (HeckeWeil.Money.payLeaf 1 1 1)
                                                      have q221 := fun (q187 : q188 = q188) (q189 : q190 = q190) (q191 : HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1) = HeckeWeil.Money.scale 1 1)
                                                        (q192 : q190 < HeckeWeil.Money.NormLemma.qp 0 1) => have q203 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q199) q202 (HeckeWeil.Money.flipEq _ _ q187) :);
                                                        have q206 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q204 q205 (HeckeWeil.Money.flipEq _ _ q189) :); have q211 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q209 q210
                                                        (HeckeWeil.Money.weakenEq _ _ q191) :); have q213 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q212 (@HeckeWeil.Money.payLeft 2 _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ _
                                                        (@HeckeWeil.Money.payLeaf 0 2 _))) q192 :); have q220 := (fun (q193 : q194 ≤ 1) => have q217 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q215
                                                        (HeckeWeil.Money.payLeft _ _ _ q214 _ q216) q193 :); have q218 := (HeckeWeil.Money.stepLT _ _ _ q211 (HeckeWeil.Money.stepTL _ _ _ q213 q217) :);
                                                        have q219 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q203 q206) q218 :); (HeckeWeil.Money.crash _ q219 :) :); (HeckeWeil.Money.refuteLe _ _ q220 :)
                                                      have q222 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                      have q223 := HeckeWeil.Money.NormLemma.tr _ _ _ q222 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
                                                      have q224 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q223
                                                      have q225 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 1)
                                                      have q226 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q224 q225)
                                                      have q227 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 3000)
                                                      have q228 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                      have q229 := HeckeWeil.Money.NormLemma.tr _ _ _ q228 (HeckeWeil.Money.NormLemma.rpnat q3 99)
                                                      have q230 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q229
                                                      have q231 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q230 (HeckeWeil.Money.NormLemma.qp_nat 2999)
                                                      have q232 := HeckeWeil.Money.NormLemma.tr _ _ _ q231 (HeckeWeil.Money.NormLemma.rpnat q6 2999)
                                                      have q233 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X p ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 3000)))) _ (HeckeWeil.Money.Translate.rpowN
                                                        (Param.P p) 3000) q232
                                                      have q234 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q233)
                                                      have q235 := HeckeWeil.Money.NormLemma.tr _ _ _ q234 (HeckeWeil.Money.NormLemma.ti1' q17)
                                                      have q236 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q227 q235)
                                                      have q237 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q236)
                                                      have q238 := HeckeWeil.Money.NormLemma.tr _ (1 + -(2 * (1 / Param.P p ^ 3000))) _ (HeckeWeil.Money.Translate.rsub 1 (2 * δ p)) q237
                                                      have q243 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
                                                      have q244 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q243
                                                      let q245 := q25 + q165
                                                      have q246 := HeckeWeil.Money.payLeft _ _ _ q245 _ (HeckeWeil.Money.payLeft _ _ _ q182 _ q244)
                                                      have q247 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ q26
                                                        (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q165 q25 q26 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q149 q31 q26 q124))) q246
                                                      have q248 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 75482795759870253719299608918944551738015744
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q249 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q248
                                                      have q250 := HeckeWeil.Money.payRight _ _ _
                                                        (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1) _ q249
                                                      have q251 := HeckeWeil.Money.payLeft _ _ _ q245 _ (HeckeWeil.Money.payLeft _ _ _ q182 _ q250)
                                                      let q252 := q184 + q245
                                                      have q253 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q252
                                                        (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q182 + q245) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q251
                                                      have q254 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q247 (HeckeWeil.Money.payNeg _ _ _ _ q253)
                                                      let q255 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q182
                                                      let q256 := q25 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q27 + q31)
                                                      have q257 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q255 + q256) q252 (q26 + 1 + -HeckeWeil.Money.scale 128 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 1 0))) q254
                                                      have q258 := HeckeWeil.Money.payLeaf 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999988628273721052617958749215681541454025457663998267 1733 q10
                                                      have q259 := HeckeWeil.Money.payLeft _ _ _
                                                        (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963273664420590032576861441994496688705765376
                                                        (Real.log 1)) _ q258
                                                      have q260 := HeckeWeil.Money.payRight _ _ _
                                                        (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q38 _ q259)
                                                      have q261 := HeckeWeil.Money.payLe _ _ _ _ _ _ q257 (HeckeWeil.Money.payLeft _ _ _ q256 _ q260) (@HeckeWeil.Money.Bridge.tangent _ q10 q26 (@HeckeWeil.Money.Bridge.right q10) 128
                                                        (HeckeWeil.Money.DB.mulPP _ _ q135 q143))
                                                      have q262 := HeckeWeil.Money.payRight _ _ _
                                                        (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q11 _ q38 _
                                                        (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ _
                                                        (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962683955078716046219679413799817434395312128 589709341873986357182028194679254310453248 _)))
                                                      have q263 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q264 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q263
                                                      have q265 := HeckeWeil.Money.payRight _ _ _
                                                        (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q264
                                                      have q266 := HeckeWeil.Money.payLeft _ _ _ q256 _ (HeckeWeil.Money.payLeft _ _ _ q39 _ q265)
                                                      have q267 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2
                                                        (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q39 + q256) (q40 + q256) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q266
                                                      have q268 := HeckeWeil.Money.payRight _ _ _ q40 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q32 q25 _
                                                        (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q28 q31 _ (HeckeWeil.Money.payLeft _ _ _ q27 _ q114)))
                                                      have q269 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      let q281 := HeckeWeil.Money.scale 8862 q15
                                                      have q282 := HeckeWeil.Money.payLeft _ _ _ q281 _ (HeckeWeil.Money.payLeaf 0 2658600000 q4)
                                                      let q283 := HeckeWeil.Money.scale 8862 q18
                                                      let q284 := HeckeWeil.Money.scale 2658600000 q22
                                                      let q285 := HeckeWeil.Money.scale 8862 q21 + q284
                                                      let q286 := q283 + q285
                                                      let q287 := HeckeWeil.Money.scale 2658600000 q10
                                                      let q288 := HeckeWeil.Money.scale 26586000 q7
                                                      let q289 := q287 + (HeckeWeil.Money.scale 8862 (Real.log 1) + q288)
                                                      let q290 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q289
                                                      have q291 := HeckeWeil.Money.payRight _ _ _ q290 _ (HeckeWeil.Money.payLeft _ _ _ q286 _ q282)
                                                      let q292 := q34 + q281
                                                      let q293 := q292 + q286
                                                      let q294 := HeckeWeil.Money.scale 2658600000 q4 + q281
                                                      let q295 := q294 + q286
                                                      have q296 := HeckeWeil.Money.payScale 26586000 100 (q290 + q293) (q290 + q295) q4 q291
                                                      have q297 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8862 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 26586000 26586000 q7)
                                                      have q298 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                        (HeckeWeil.Money.payRight _ _ _ q287 _ q297)
                                                      have q300 := HeckeWeil.Money.payRight _ _ _ q290 _ (@HeckeWeil.Money.payLeft 8862 q292 _ q286 q15 (@HeckeWeil.Money.payRight 8862 q281 _ q34 q15
                                                        (@HeckeWeil.Money.payLeaf 8862 8862 q15)))
                                                      have q302 := HeckeWeil.Money.payLeft _ _ _ q285 _ (HeckeWeil.Money.payLeaf 0 8862 q18)
                                                      have q303 := HeckeWeil.Money.payRight _ _ _ (q34 + HeckeWeil.Money.scale 17724 q15) _ q302
                                                      have q304 := HeckeWeil.Money.payRight _ _ _ q34 _ (HeckeWeil.Money.payLeaf 8862 8862 q15)
                                                      let q305 := q52 + q285
                                                      have q306 := HeckeWeil.Money.payRight _ _ _ q290 _ (HeckeWeil.Money.payLeft _ _ _ q305 _ q304)
                                                      have q308 := HeckeWeil.Money.payLeft _ _ _ q288 _ (HeckeWeil.Money.payLeaf 8862 8862 (Real.log 1))
                                                      let q309 := HeckeWeil.Money.scale 17724 (Real.log 1) + q288
                                                      have q310 := HeckeWeil.Money.payRight 8862 (HeckeWeil.Money.scale 8862 (Real.log 1) + q288) q309 q287 (Real.log 1) q308
                                                      have q311 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q310
                                                      let q312 := q292 + q305
                                                      have q314 := HeckeWeil.Money.payLeft _ _ _ q309 _ (HeckeWeil.Money.payLeaf 0 2658600000 q10)
                                                      let q315 := q82 + q309
                                                      have q316 := HeckeWeil.Money.payRight 2658600000 q315 (q287 + q309) (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q10 q314
                                                      have q317 := HeckeWeil.Money.payRight _ _ _ q292 _ (@HeckeWeil.Money.payRight 2658600000 q285 _ q52 q22 (@HeckeWeil.Money.payRight 2658600000 q284 _ _ q22
                                                        (@HeckeWeil.Money.payLeaf 2658600000 2658600000 q22)))
                                                      let q318 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q315
                                                      let q322 := HeckeWeil.Money.scale 5317200000 q22
                                                      have q323 := HeckeWeil.Money.payLeft _ _ _ q322 _ (HeckeWeil.Money.payLeaf 0 8862 q21)
                                                      have q324 := HeckeWeil.Money.payRight _ _ _ q292 _ (HeckeWeil.Money.payRight _ _ _ q52 _ q323)
                                                      have q325 := HeckeWeil.Money.payLeaf 27724 8862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q326 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q325
                                                      let q327 := q96 + q322
                                                      have q328 := HeckeWeil.Money.payLeft _ _ _ (q292 + (q52 + q327)) _ (HeckeWeil.Money.payLeft _ _ _ q315 _ q326)
                                                      have q329 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q328 (@HeckeWeil.Money.payRight 8862 _ _ _ q18 (@HeckeWeil.Money.payRight 8862 _ _ q292 q18
                                                        (@HeckeWeil.Money.payLeft 8862 q52 q283 q327 q18 (HeckeWeil.Money.payLeaf 0 8862 q18))))
                                                      have q331 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 36586 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 6931 1)
                                                      let q332 := q292 + (q283 + q327)
                                                      have q333 := HeckeWeil.Money.payLeft _ _ _ q332 _ (HeckeWeil.Money.payLeft _ _ _ q315 _ q331)
                                                      let q334 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 36586 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q315 + q332
                                                      let q335 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 36586 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q315
                                                      have q336 := HeckeWeil.Money.payScale 1 6931 q334 (q335 + q332) 1 q333
                                                      have q337 := HeckeWeil.Money.payLeaf 36586 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q338 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q337
                                                      have q339 := HeckeWeil.Money.payLeft _ _ _ q332 _ (HeckeWeil.Money.payLeft _ _ _ q315 _ q338)
                                                      let q340 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 46586 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q315
                                                      have q341 := HeckeWeil.Money.payScale 1 10000 q334 (q340 + q332) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q339
                                                      have q342 := HeckeWeil.Money.payRight _ _ _ q292 _ (@HeckeWeil.Money.payRight 2658600000 _ q327 q283 q22 (@HeckeWeil.Money.payRight 2658600000 q284 q322 q96 q22
                                                        (@HeckeWeil.Money.payLeaf 2658600000 2658600000 q22)))
                                                      have q345 := HeckeWeil.Money.payLeaf 46586 8862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q346 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q345
                                                      let q347 := q294 + (q283 + (q96 + q284))
                                                      have q348 := HeckeWeil.Money.payLeft _ _ _ q347 _ (HeckeWeil.Money.payLeft _ _ _ q289 _ q346)
                                                      let q349 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 55448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q289
                                                      have q350 := HeckeWeil.Money.payScale 8862 1 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 46586 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q289 + q347) (q349 + q347) (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) q348
                                                      have q351 := HeckeWeil.Money.payRight _ _ _ q349 _ (@HeckeWeil.Money.payRight 8862 _ q286 q294 q21 (@HeckeWeil.Money.payRight 8862 _ q285 q283 q21
                                                        (@HeckeWeil.Money.payLeft 8862 q96 _ q284 q21 (HeckeWeil.Money.payLeaf 0 8862 q21))))
                                                      have q353 := HeckeWeil.Money.payLeaf 27724 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q354 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q353
                                                      have q355 := HeckeWeil.Money.payLeft _ _ _ q295 _ (HeckeWeil.Money.payLeft _ _ _ q289 _ q354)
                                                      have q356 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q289 + q295) (q349 + q295) (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) q355
                                                      have q362 := fun (q270 : q7 = HeckeWeil.Money.scale 100 q4) (q271 : q15 = HeckeWeil.Money.scale 3000 q7) (q272 : q18 = -q15) (q273 : Real.log 1 = 0) (q274 : q22 = q10)
                                                        (q275 : q21 = Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q18) (q276 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        (q277 : q22 ≤ q4) (q278 : 0 < q10) (q279 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q21) =>
                                                        have q299 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q296 (HeckeWeil.Money.payLeft _ _ _ q293 _ q298) (HeckeWeil.Money.flipEq _ _ q270) :); have q301 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                        (@HeckeWeil.Money.payScale 8862 3000 _ _ q7 (HeckeWeil.Money.payLeft _ _ _ q293 _ q298)) q300 (HeckeWeil.Money.flipEq _ _ q271) :); have q307 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                        (HeckeWeil.Money.payRight _ _ _ q290 _ q303) (HeckeWeil.Money.payNeg _ _ _ _ q306) (@HeckeWeil.Money.weakenEq q18 _ q272) :); have q313 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                        (@HeckeWeil.Money.payZero 8862 _) (HeckeWeil.Money.payLeft _ _ _ q312 _ q311) (HeckeWeil.Money.flipEq _ _ q273) :); have q319 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                        (HeckeWeil.Money.payLeft _ _ _ q312 _ q316) (HeckeWeil.Money.payRight _ _ _ q318 _ q317) (HeckeWeil.Money.flipEq _ _ q274) :); have q320 := (HeckeWeil.Money.stepLL _ _ _ q307
                                                        (HeckeWeil.Money.stepLL _ _ _ q313 q319) :); have q321 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q299 q301) q320 :);
                                                        have q330 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q318 _ q324) q329 (@HeckeWeil.Money.weakenEq q21 _ q275) :);
                                                        have q343 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q340 _ q342) (@HeckeWeil.Money.payRight 2658600000 _ _ q340 q4
                                                        (@HeckeWeil.Money.payLeft 2658600000 q292 q294 _ q4 q282)) q277 :); have q344 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q336 q341 q276) q343 :);
                                                        have q352 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 8862 _ _ _ _ (@HeckeWeil.Money.payRight 8862 q289 _ _ _ q310))
                                                        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q350 q351) q279 :); have q361 := (fun (q280 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                        have q357 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q356 (@HeckeWeil.Money.payLeft 6931 _ q290 q295 _ (@HeckeWeil.Money.payLeft 6931 _ _ q289 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _
                                                        (HeckeWeil.Money.payLeaf 0 6931 1)))) q280 :); have q358 := (HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 2658599999 _ _ _ _ q10 (@HeckeWeil.Money.payZero 2658600000 _)
                                                        (@HeckeWeil.Money.payLeft 2658600000 q340 _ _ q10 (@HeckeWeil.Money.payRight 2658600000 q315 _ _ q10 q314)) q278) (HeckeWeil.Money.stepTT _ _ _ q352 q357) :);
                                                        have q359 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q330 q344) q358 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q321 q359) :) :);
                                                        (HeckeWeil.Money.refuteLt _ _ q361 :)
                                                      have q368 := fun (q1 : ¬1 / 2 ≤ 1 - 2 * δ p) => have q239 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q226 q238) q1 :);
                                                        have q240 := (HeckeWeil.Money.protectCut _ q221 (HeckeWeil.Money.NormLemma.rr q188) (HeckeWeil.Money.NormLemma.rr q190) (HeckeWeil.Money.DB.qVal 0 1)
                                                        (HeckeWeil.Money.refuteLe _ _ q239) :); have q241 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ q194 _ (@HeckeWeil.Money.Bridge.dyadic _ q20 q21
                                                        (@HeckeWeil.Money.Bridge.right q20) 1) HeckeWeil.Money.DB.onePos q240 :); have q242 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q173 _ q178)
                                                        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q185 q186) q241 :); have q363 := (HeckeWeil.Money.protectCut _ q362 (HeckeWeil.Money.DB.powLog q3 100) (HeckeWeil.Money.DB.powLog q6 3000)
                                                        (Real.log_inv q14) Real.log_one (HeckeWeil.Money.DB.rpLog _ _ _ q85 q86) (HeckeWeil.Money.DB.mulLogP _ _ q110) HeckeWeil.Money.LogConst.lower q167
                                                        (HeckeWeil.Money.DB.mulPP _ _ q135 q143) q241 :); have q364 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q269 2) HeckeWeil.Money.DB.onePos q363 :); have q365 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                        (HeckeWeil.Money.payLeft _ _ _ q256 _ q262) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q267 q268) q364 :); have q366 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTT _ _ _ q174 q242)
                                                        (HeckeWeil.Money.stepLL _ _ _ q261 q365) :); have q367 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q71 q113) (HeckeWeil.Money.stepTT _ _ _ q169 q366) :);
                                                        (HeckeWeil.Money.crash _ q367 :)
                                                      exact Classical.byContradiction q368)

lemma θ_pos (p : Param) : 0 < θ p := lt_of_lt_of_le (by norm_num) (θ_half p)

namespace Stars
variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} {T : TensorModel s} {p : Param} {ι : Type}

/-- Cluster of rounded and unrounded block sums, with moment bounds. -/
structure Cluster (D : Stars T p ι) (B : ℝ) (A : Set ℕ) (X : Option ι → s.X) where
  x : V → Option p.Γ → s.X
  nn : 0 ≤ B
  ch (v c) : s.meter.Ch A (x v c)
  diff (v c) : Bnd (x v none) (x v (some c)) (θ p) (B/(2*θ p))
  cap (l) : Capped (X l)
  supp (l) : T.block.On A (X l)
  upper (l) : Bnd (star T D.code x l) (X l) (δ p) (δ p * B)
  lower (l) : Bnd (X l) (star T D.code x l) (δ p) (δ p * B)

variable {D : Stars T p ι} {B B' : ℝ} {A A' : Set ℕ} {X X' : Option ι → s.X}

lemma empty (D : Stars T p ι) (A) : Nonempty (D.Cluster 0 A (fun _ => 0)) := by
  have e (l) : star T D.code (fun _ _ => 0) l = 0 := T.law.zero
  exact ⟨{
    x := fun _ _ => 0
    nn := le_rfl
    ch _ _ := s.meter.ch_zero _
    diff _ _ := by rw [zero_div]; exact Bnd.self s.normalized (θ_pos p) _
    cap _ := capped_zero
    supp _ := T.block.on_zero _
    upper _ := by rw [e, mul_zero]; exact Bnd.self s.normalized (δ_pos p) _
    lower _ := by rw [e, mul_zero]; exact Bnd.self s.normalized (δ_pos p) _
  }⟩

lemma Cluster.cell_on (C : D.Cluster B A X) (v c) : T.block.On A (C.x v c) :=
  T.ch_on (C.ch v c)

lemma Cluster.star_on (C : D.Cluster B A X) (l) : T.block.On A (star T D.code C.x l) :=
  T.phi_on (fun v => C.ch v _)

lemma Cluster.add (C : D.Cluster B A X) (C' : D.Cluster B' A' X') (hd : Disjoint A A')
    {E} (hA : A ⊆ E) (hA' : A' ⊆ E) :
    Nonempty (D.Cluster (B+B') E (fun l => cadd (X l) (X' l))) := by
  have e (l) : star T D.code (fun v c => cadd (C.x v c) (C'.x v c)) l =
      cadd (star T D.code C.x l) (star T D.code C'.x l) :=
    T.phi_add hd (fun v => C.ch v _) (fun v => C'.ch v _)
  exact ⟨{
    x v c := cadd (C.x v c) (C'.x v c)
    nn := add_nonneg C.nn C'.nn
    ch v c := ((C.ch v c).cadd (C'.ch v c) hd).mono (Set.union_subset hA hA')
    diff v c := by
      rw [add_div]
      exact (C.diff v c).add (C'.diff v c) hd (C.cell_on v _) (C.cell_on v _)
        (C'.cell_on v _) (C'.cell_on v _)
    cap l := (C.cap l).cadd (C'.cap l)
    supp l := ((C.supp l).mono hA).cadd ((C'.supp l).mono hA')
    upper l := by
      rw [e, mul_add]
      exact (C.upper l).add (C'.upper l) hd (C.star_on l) (C.supp l) (C'.star_on l) (C'.supp l)
    lower l := by
      rw [e, mul_add]
      exact (C.lower l).add (C'.lower l) hd (C.supp l) (C.star_on l) (C'.supp l) (C'.star_on l)
  }⟩

lemma scaled (D : Stars T p ι) (v c) {a : ℝ} (ha : 0 ≤ a) :
    Bnd (dil a (D.x v none)) (dil a (D.x v (some c))) (θ p) (a^2/(2*θ p)) := by
  refine ⟨θ_pos p, moment_dil ha ?_⟩
  rw [D.diff, show a^2/(2*θ p)/θ p = ((1:NNReal):ℝ) * ((θ p)⁻¹ * a)^2/2 by
    rw [NNReal.coe_one]; ring]
  exact Moment.gaussian ..

/-- Single-register clusters for sufficiently small weights, simultaneously
for the finitely many legs and all fresh copies. -/
lemma fresh [Finite ι] (D : Stars T p ι) :
    ∃ η : ℝ, 0 < η ∧ ∀ (j : ℕ) {a}, 0 < a → a ≤ η →
      Nonempty (D.Cluster (a^2) (D.bits j) (fun l => dil a (s.meter.act (D.copy j) (D.probe l)))) := by
  obtain ⟨η, hη, hk⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (eventually_all.mpr (fun l => (D.regular l).cost_mesh))
  refine ⟨η, hη, fun j a ha ha' => ?_⟩
  have k := hk (x := a) (by simpa [Real.dist_eq, abs_of_pos ha])
  have e (l) : star T D.code (fun v c => dil a (s.meter.act (D.copy j) (D.x v c))) l =
      s.meter.act (D.copy j) (dil a (D.ray l)) := by
    rw [star, T.dilate, T.law.act, ← gateAct_dil]
    rfl
  exact ⟨{
    x v c := dil a (s.meter.act (D.copy j) (D.x v c))
    nn := sq_nonneg _
    ch v c := (D.ch j v c).dil _
    diff v c := by
      rw [←gateAct_dil, ←gateAct_dil]
      exact (D.scaled v c ha.le).act _
    cap l := (D.probe_act_cap j l).dil _
    supp l := (D.probe_on j l).dil _
    upper l := by rw [e, ← gateAct_dil]; exact (k l ha.le).1.act _
    lower l := by rw [e, ← gateAct_dil]; exact (k l ha.le).2.act _
  }⟩

end Stars
end OAI.NumberTheory.ShaFiniteness.Edge
