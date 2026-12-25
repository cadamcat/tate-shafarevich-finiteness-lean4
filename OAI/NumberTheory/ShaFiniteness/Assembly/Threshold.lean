-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Assembly.Trial

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Terminal

variable {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)]

def SmallIntegral (I : Set ℝ) (f : ℝ → ℝ) (C : ℝ) : Prop :=
  IntegrableOn f I volume ∧ ∫ t in I, f t ≤ C

/-- Proxy test cost on a pair of masks. `c₀`, `c` are crossing costs;
`s` is added to each as slack. `D` is summed discrepancy in reduction,
`a` is the size of the event. `g` here is the degree of the field. -/
def proxy (u : Param) (s g a c₀ c D : ℝ) :=
  (2 * g * ((c₀ + s) + (c + s)) + D) / (a * u.P)

lemma proxy_small (hi : volume.real I ≤ 1e21)
    {u : Param} {s g a : ℝ} (hs : 0 < s) (hg : 0 < g) (ha : 0 < a)
    (hga : g ≤ a * (2 * u.X ^ 40))
    {c₀ c D : ℝ → ℝ} (h₀ : SmallIntegral I c₀ (u.X ^ 52 * s))
    (hc : SmallIntegral I c (u.X ^ 52 * s))
    (hd : SmallIntegral I D (a * (s * u.P / 1e300))) :
    SmallIntegral I (fun t => proxy u s g a (c₀ t) (c t) (D t)) (s / 1e200) := by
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
   let q10 := Measure.restrict volume I
   have q11 := @integral_div ℝ Real.measureSpace.toMeasurableSpace q10 ℝ Real.instRCLike (a * Param.P u) (fun t => 2 * g * (c₀ t + s + (c t + s)) + D t)
   have q12 := @congrArg _ Prop _ _ (fun _a => _a ≤ s / OfScientific.ofScientific 1 false 200) q11
   have q13 := @congrArg _ Prop _ _ (fun _a => _a / (a * Param.P u) ≤ s / OfScientific.ofScientific 1 false 200) (@integral_add ℝ ℝ _ _ _ q10 _ D q8 (@And.left _ _ hd))
   let q14 := ∫ (a : ℝ), D a ∂q10
   have q15 := @integral_const_mul ℝ Real.measureSpace.toMeasurableSpace q10 ℝ Real.instRCLike (2 * g) (fun a => c₀ a + s + (c a + s))
   have q16 := @congrArg _ Prop _ _ (fun _a => (_a + q14) / (a * Param.P u) ≤ s / OfScientific.ofScientific 1 false 200) q15
   have q17 := @congrArg _ Prop _ _ (fun _a => (2 * g * _a + q14) / (a * Param.P u) ≤ s / OfScientific.ofScientific 1 false 200) (integral_add q5 q6)
   have q18 := @congrArg _ Prop _ _ (fun _a => (2 * g * (_a + ∫ (a : ℝ), c a + s ∂q10) + q14) / (a * Param.P u) ≤ s / OfScientific.ofScientific 1 false 200) (integral_add (@And.left _ _ h₀) q4)
   let q19 := ∫ (a : ℝ), c₀ a ∂q10
   have q20 := @congrArg _ Prop _ _ (fun _a => (2 * g * (q19 + ∫ (a : ℝ), s ∂q10 + _a) + q14) / (a * Param.P u) ≤ s / OfScientific.ofScientific 1 false 200) (integral_add (@And.left _ _ hc) q4)
   have q21 := @setIntegral_const ℝ _ Real.measureSpace.toMeasurableSpace _ _ I volume Real.instCompleteSpace s
   let q22 := ∫ (a : ℝ), c a ∂q10
   have q23 := @congrArg _ Prop _ _ (fun _a => (2 * g * (q19 + _a + (q22 + _a)) + q14) / (a * Param.P u) ≤ s / OfScientific.ofScientific 1 false 200) q21
   let q24 := Measure.real volume I
   have q25 := @congrArg _ Prop _ _ (fun _a => (2 * g * (q19 + _a + (q22 + _a)) + q14) / (a * Param.P u) ≤ s / OfScientific.ofScientific 1 false 200) (@smul_eq_mul ℝ Real.instMul q24 s)
   let q27 := q24 * s
   let q28 := HeckeWeil.Money.scale 7098368 (Real.log q24)
   let q29 := s * q24
   let q30 := q19 + q29
   let q31 := q22 + q29
   let q32 := q30 + q31
   let q33 := Real.log q32
   let q34 := HeckeWeil.Money.scale 7098368 q33
   let q35 : ℝ := Nat.cast (Param.r u)
   let q36 := Real.log (q35 ^ 52)
   let q37 := q34 + HeckeWeil.Money.scale 7098368 q36
   let q38 := q28 + q37
   let q39 := HeckeWeil.Money.scale 7098368 (Real.log s)
   let q40 := Real.log q35
   let q41 := HeckeWeil.Money.scale 7098368 (Real.log q29)
   have q42 := HeckeWeil.Money.payLeft _ _ _ q41 _ (HeckeWeil.Money.payLeaf 0 369115136 q40)
   have q43 := HeckeWeil.Money.payLeft _ _ _ q38 _ (HeckeWeil.Money.payRight _ _ _ q39 _ q42)
   let q44 : ℝ := Nat.cast u.t
   let q45 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q44
   let q46 := HeckeWeil.Money.scale 369115136 q45
   let q47 := q46 + HeckeWeil.Money.scale 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999984103961920251776232843915408101429973452146334401 (Real.log 1)
   let q48 := HeckeWeil.Money.scale 1811935547380613130249777109652679372360908800000000000000000000000000000000000000000000000000000000181193554738061313024977710965267937236105076736 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q47
   let q49 := HeckeWeil.Money.scale 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q48
   let q50 := q35 ^ 52 * s
   let q51 := Real.log q50
   let q52 := HeckeWeil.Money.scale 7098368 q51
   let q53 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q44)
   let q54 := HeckeWeil.Money.scale 369115136 q53
   let q55 := Real.log q45
   let q56 := Real.log q44
   let q57 := HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 q56
   let q58 := HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 q55 + q57
   let q59 := HeckeWeil.Money.scale 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999984103961920251776232843915408101429973452146334401 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q58
   let q60 := q52 + q54 + q59
   let q61 := q60 + (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   have q62 := HeckeWeil.Money.payLeft _ _ _ q61 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q43)
   let q63 := HeckeWeil.Money.scale 0 q40
   let q64 := q63 + q41
   let q65 := q39 + q64
   let q66 := q39 + (HeckeWeil.Money.scale 369115136 q40 + q41) + q38
   let q67 := q49 + q66 + q61
   have q68 := HeckeWeil.Money.payScale 7098368 52 (q49 + (q65 + q38) + q61) q67 q40 q62
   have q69 := HeckeWeil.Money.payRight _ _ _ q65 _ (@HeckeWeil.Money.payRight 7098368 q37 _ q28 q36 (@HeckeWeil.Money.payRight 7098368 _ _ q34 q36 (@HeckeWeil.Money.payLeaf 7098368 7098368 q36)))
   have q70 := HeckeWeil.Money.payLeft _ _ _ q61 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q69)
   have q71 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q35 52)
   let q72 := q65 + (q28 + (q34 + HeckeWeil.Money.scale 14196736 q36))
   have q73 := HeckeWeil.Money.payLeaf 125603372144424102188914549241123734092058198016 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q74 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q73
   have q75 := HeckeWeil.Money.payLeft _ _ _ q72 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q74)
   let q76 := HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q48 + q72
   let q77 := q76 + q61
   have q78 := HeckeWeil.Money.payScale 125603372144424102188914549241123734092058198016 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q77 (q49 + q72 + q61) 1
     (HeckeWeil.Money.payLeft _ _ _ q61 _ q75)
   have q79 := HeckeWeil.Money.payLeaf 125603372144424102188914549241123734092058198016 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q80 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 1) _ q79
   have q81 := HeckeWeil.Money.payLeft _ _ _ q72 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q80)
   have q82 := HeckeWeil.Money.payScale 125603372144424102188914549241123734092058198016 1 q77
     (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q48 + q72 + q61)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q61 _ q81)
   have q83 := HeckeWeil.Money.payLe _ _ _ _ _ _ q78 q82 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q84 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q68 q70 q71) q83
   have q85 := HeckeWeil.Money.payLeaf 125603372144424102188914549241123734092058198016 125603372144424102188914549241123734092058198016 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q86 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ q85
   have q87 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q86
   have q88 := HeckeWeil.Money.payRight _ _ _ q76 _ (HeckeWeil.Money.payRight _ _ _ q60 _ q87)
   have q89 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q61 _ q81) q88 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have q90 := HeckeWeil.Money.payLeaf 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999984103961920251776232843915408101429973452146334401 125603372144424102188914549241123734092029804544
     (Real.log 1)
   have q91 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1811935547380613130249777109652679372360908800000000000000000000000000000000000000000000000000000000181193554738061313024977710965267937236105076736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q46 _ q90)
   have q92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q91
   have q93 := HeckeWeil.Money.payLeft _ _ _ (q60 + (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))) _
     (HeckeWeil.Money.payLeft _ _ _ q72 _ q92)
   have q94 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 125603372144424102188914549241123734092029804544 _) q93 (HeckeWeil.Money.flipEq _ _ Real.log_one)
   have q95 := HeckeWeil.Money.payLeaf 0 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))
   have q96 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ q95
   have q97 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q96
   have q98 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q97
   let q99 := q46 + HeckeWeil.Money.scale 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999984229565292396200335032829957342553707544176138945 (Real.log 1)
   let q100 := HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1811935547380613130249777109652679372360908800000000000000000000000000000000000000000000000000000000181193554738061313024977710965267937236105076736
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q99) + q72
   have q101 := HeckeWeil.Money.payRight _ _ _ q100 _ (HeckeWeil.Money.payRight _ _ _ q60 _ q98)
   have q102 := HeckeWeil.Money.payLeaf 1811935547380613130249777109652679372360908800000000000000000000000000000000000000000000000000000000181193554738061313024977710965267937236105076736 149065728 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q103 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q99 _ q102)
   let q104 := q60 + (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   have q105 := HeckeWeil.Money.payLeft _ _ _ q104 _ (HeckeWeil.Money.payLeft _ _ _ q72 _ q103)
   let q106 := HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1811935547380613130249777109652679372360908800000000000000000000000000000000000000000000000000000000181193554738061313024977710965267937236254142464
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q99) + q72
   let q107 := q106 + q104
   have q108 := HeckeWeil.Money.payScale 7098368 21 (q100 + q104) q107 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q105
   have q109 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))
   have q110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0))) _ q109
   have q111 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q110
   have q112 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q111
   have q113 := HeckeWeil.Money.payRight _ _ _ q106 _ (HeckeWeil.Money.payRight _ _ _ q60 _ q112)
   have q114 := HeckeWeil.Money.payLe _ _ _ _ _ _ q101 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q108 q113) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 999999999999999999999 1 21 476837158203124 rfl))
   have q115 := HeckeWeil.Money.stepLL _ _ _ q89 (HeckeWeil.Money.stepLL _ _ _ q94 q114)
   have q116 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))
   have q117 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q116
   have q118 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ q117
   have q119 := HeckeWeil.Money.payRight _ _ _ q106 _ (HeckeWeil.Money.payRight _ _ _ q60 _ q118)
   have q120 := HeckeWeil.Money.payScale 7098368 1 q107 (q106 + (q60 + (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) q119
   have q121 := HeckeWeil.Money.payLeaf 28393472 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
   have q122 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q121
   have q123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q122
   have q124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ q123
   have q125 := HeckeWeil.Money.payRight _ _ _ q106 _ (HeckeWeil.Money.payRight _ _ _ q60 _ q124)
   have q126 := HeckeWeil.Money.payLe _ _ _ _ _ _ q113 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q120 q125) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 476837158203124 152587890624 1 3124 rfl))
   have q127 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q116
   have q128 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ q127
   have q129 := HeckeWeil.Money.payRight _ _ _ q106 _ (HeckeWeil.Money.payRight _ _ _ q60 _ q128)
   have q130 := HeckeWeil.Money.payLeaf 35491840 21295104 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
   have q131 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q130
   have q132 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q131
   have q133 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ q132
   have q134 := HeckeWeil.Money.payRight _ _ _ q106 _ (HeckeWeil.Money.payRight _ _ _ q60 _ q133)
   have q135 := HeckeWeil.Money.payScale 7098368 3 (q106 + (q60 + (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))))
     (q106 + (q60 + (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 56786944 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) q134
   have q136 := HeckeWeil.Money.payLeaf 149065728 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q137 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 56786944 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ q136
   have q138 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q137
   have q139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ q138
   have q140 := HeckeWeil.Money.payRight _ _ _ q106 _ (HeckeWeil.Money.payRight _ _ _ q60 _ q139)
   have q141 := HeckeWeil.Money.payLe _ _ _ _ _ _ q129 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q135 q140) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 152587890624 3124 3 4 rfl))
   have q142 := HeckeWeil.Money.payLeaf 28393472 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))
   have q143 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 156164096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q142
   have q144 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q143
   have q145 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ q144
   have q146 := HeckeWeil.Money.payRight _ _ _ q106 _ (HeckeWeil.Money.payRight _ _ _ q60 _ q145)
   have q147 := HeckeWeil.Money.payLeaf 156164096 141967360 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q148 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ q147
   have q149 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q148
   have q150 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ q149
   have q151 := HeckeWeil.Money.payRight _ _ _ q106 _ (HeckeWeil.Money.payRight _ _ _ q60 _ q150)
   let q152 := q60 + (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   have q153 := HeckeWeil.Money.payScale 28393472 5 (q106 + (q60 + (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 156164096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))))) (q106 + q152)
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q151
   have q154 := HeckeWeil.Money.payLeaf 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999984229565292396200335032829957342553707544176138945 28393472 (Real.log 1)
   have q155 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1811935547380613130249777109652679372360908800000000000000000000000000000000000000000000000000000000181193554738061313024977710965267937236254142464 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q46 _ q154)
   have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q155
   have q157 := HeckeWeil.Money.payLeft _ _ _ q152 _ (HeckeWeil.Money.payLeft _ _ _ q72 _ q156)
   have q158 := HeckeWeil.Money.payLe _ _ _ _ _ _ q146 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q153 q157) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3124 4 5 0 rfl))
   have q159 := HeckeWeil.Money.stepLL _ _ _ q126 (HeckeWeil.Money.stepLL _ _ _ q141 q158)
   have q160 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999984229565292396200335032829957342553707544204532417 (Real.log 1)) _
     (HeckeWeil.Money.payLeaf 0 369115136 q45)
   have q161 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1811935547380613130249777109652679372360908800000000000000000000000000000000000000000000000000000000181193554738061313024977710965267937236254142464 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q160
   have q162 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q161
   have q163 := HeckeWeil.Money.payLeft _ _ _ q152 _ (HeckeWeil.Money.payLeft _ _ _ q72 _ q162)
   have q164 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _
     (@HeckeWeil.Money.payLeft 369115136 _ _ q59 q53 (@HeckeWeil.Money.payRight 369115136 q54 _ q52 q53 (@HeckeWeil.Money.payLeaf 369115136 369115136 q53)))
   let q165 := HeckeWeil.Money.scale 0 q45
   let q166 := q165 + HeckeWeil.Money.scale 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999984229565292396200335032829957342553707544204532417 (Real.log 1)
   let q167 := HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1811935547380613130249777109652679372360908800000000000000000000000000000000000000000000000000000000181193554738061313024977710965267937236254142464
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q166)
   have q168 := HeckeWeil.Money.payRight _ _ _ (q167 + q72) _ q164
   have q169 := HeckeWeil.Money.NormLemma.ticomm q44 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q170 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q171 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q169 q170)
   let q172 := HeckeWeil.Money.scale 0 (Real.log s) + q64
   have q173 := HeckeWeil.Money.payRight _ _ _ q172 _ (@HeckeWeil.Money.payRight 7098368 q37 _ q28 q36 (@HeckeWeil.Money.payRight 7098368 _ _ q34 q36 (@HeckeWeil.Money.payLeaf 7098368 7098368 q36)))
   let q174 := HeckeWeil.Money.scale 738230272 q53
   let q175 := q52 + q174 + q59 + (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   have q176 := HeckeWeil.Money.payLeft _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q167 _ q173)
   have q177 := HeckeWeil.Money.payLeft _ _ _ q64 _ (HeckeWeil.Money.payLeaf 0 7098368 (Real.log s))
   have q178 := HeckeWeil.Money.payLeft _ _ _ (q28 + (q34 + HeckeWeil.Money.scale 14196736 q36)) _ q177
   have q179 := HeckeWeil.Money.payLeft _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q167 _ q178)
   have q180 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _
     (@HeckeWeil.Money.payLeft 7098368 _ _ q59 q51 (@HeckeWeil.Money.payLeft 7098368 q52 _ q174 q51 (@HeckeWeil.Money.payLeaf 7098368 7098368 q51)))
   let q181 := q167 + (q172 + q38)
   have q182 := HeckeWeil.Money.DB.rpPos _ q44 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q183 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q44)
   have q184 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q183
   have q185 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q184
   have q186 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q35) q185
   have q187 := HeckeWeil.Money.Translate.yes _ _ q186 (Param.r_eq u)
   have q188 := HeckeWeil.Money.stepTL _ _ _ q182 (HeckeWeil.Money.flipEq _ _ q187)
   have q189 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 52 q188) hs
   have q190 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q189)
   have q191 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q176 q179) (HeckeWeil.Money.payRight _ _ _ q181 _ q180) q190
   let q192 := HeckeWeil.Money.scale 14196736 q51
   let q193 := q192 + q174
   have q194 := HeckeWeil.Money.payLeaf 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999983978358548107352130655000858860306239360088136385 125603372144424102188914549241123734092058198016
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q195 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 q55 + HeckeWeil.Money.scale 0 q56) _ q194
   have q196 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _
     (HeckeWeil.Money.payRight _ _ _ q193 _ q195)
   have q197 := HeckeWeil.Money.payLeaf 0 125603372144424102188914549241123734092058198016 q56
   have q198 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 q55) _ q197
   have q199 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999984103961920251776232843915408101429973452146334401 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q198
   have q200 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _
     (HeckeWeil.Money.payRight _ _ _ q193 _ q199)
   have q201 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q181 _ q196) (HeckeWeil.Money.payRight _ _ _ q181 _ q200)
   have q202 := HeckeWeil.Money.payLeaf 125603372144424102188914549241123734092058198016 125603372144424102188914549241123734092058198016 q55
   have q203 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q56) _ q202
   have q204 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999983978358548107352130655000858860306239360088136385 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q203
   have q205 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _
     (HeckeWeil.Money.payRight _ _ _ q193 _ q204)
   have q214 := fun (q206 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q207 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q209 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q206 :); have q210 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q207 :); have q213 := (fun (q208 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q211 := (HeckeWeil.Money.stepTL _ _ _ q210 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q208) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q209 q211) :) :);
     (HeckeWeil.Money.refuteLe _ _ q213 :)
   have q215 := HeckeWeil.Money.protectCut _ q214 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q216 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q217 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q218 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q217
   have q219 := HeckeWeil.Money.NormLemma.tr _ _ _ q218 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q220 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q219
   have q221 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q220) (HeckeWeil.Money.NormLemma.rr q44)
   have q222 := HeckeWeil.Money.Translate.yes _ _ q221 (Param.t_big u)
   have q223 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q222
   have q224 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q215 q223)
   have q225 := HeckeWeil.Money.payLe _ _ _ _ _ _ q201 (HeckeWeil.Money.payRight _ _ _ q181 _ q205) (HeckeWeil.Money.flipEq _ _ q224)
   have q226 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q163 q168 q171) (HeckeWeil.Money.stepLL _ _ _ q191 q225)
   have q227 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q84 q115) (HeckeWeil.Money.stepLL _ _ _ q159 q226)
   have q228 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log s)) _ (@HeckeWeil.Money.payRight 7098368 _ q41 q63 _ (@HeckeWeil.Money.payLeaf 0 7098368 _))
   have q229 := HeckeWeil.Money.payRight _ _ _ q167 _ (HeckeWeil.Money.payLeft _ _ _ q38 _ q228)
   let q230 := HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 q55
   let q231 := q193 + (HeckeWeil.Money.scale 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999983978358548107352130655000858860306239360088136385 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + (q230 + HeckeWeil.Money.scale 0 q56))
   let q232 := q231 + (HeckeWeil.Money.scale 251206744288848204377829098482247468184116396032 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   let q233 := HeckeWeil.Money.scale 0 (Real.log q29)
   have q234 := HeckeWeil.Money.payLeft _ _ _ (q63 + q233) _ (HeckeWeil.Money.payLeaf 0 7098368 (Real.log s))
   have q235 := HeckeWeil.Money.payRight _ _ _ q167 _ (HeckeWeil.Money.payLeft _ _ _ q38 _ q234)
   have q236 := HeckeWeil.Money.payRight _ _ _ (q39 + (q63 + q233)) _ (@HeckeWeil.Money.payLeft 7098368 q28 _ q37 _ (@HeckeWeil.Money.payLeaf 7098368 7098368 _))
   have q237 := HeckeWeil.Money.payLeft _ _ _ q232 _ (HeckeWeil.Money.payRight _ _ _ q167 _ q236)
   have q238 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q232 _ q235) q237
   let q246 := HeckeWeil.Money.scale 4 q50
   let q248 := HeckeWeil.Money.scale 1 q22 + HeckeWeil.Money.scale 1 q31
   let q249 := HeckeWeil.Money.scale 1 q32 + q246
   let q250 := q248 + q249
   have q251 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q29) _ (HeckeWeil.Money.payLeaf 0 1 q30)
   have q252 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q19) _ q251
   let q253 := HeckeWeil.Money.scale 2 q19
   let q254 := HeckeWeil.Money.scale 0 q30
   have q255 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payLeaf 2 1 q29)
   have q256 := HeckeWeil.Money.payLeft _ _ _ q250 _ (HeckeWeil.Money.payRight _ _ _ q253 _ q255)
   have q257 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q250 q19 (@HeckeWeil.Money.payLeft 1 _ _ _ q19 (@HeckeWeil.Money.payLeaf 1 1 q19))) q256
   let q259 := q253 + (HeckeWeil.Money.scale 3 q29 + q254)
   have q260 := HeckeWeil.Money.payRight _ _ _ q259 _ (@HeckeWeil.Money.payLeft 1 _ q248 q249 q31 (@HeckeWeil.Money.payRight 1 _ _ _ q31 (@HeckeWeil.Money.payLeaf 0 1 q31)))
   let q261 := HeckeWeil.Money.scale 0 q31
   have q262 := HeckeWeil.Money.payLeft _ _ _ q261 _ (HeckeWeil.Money.payLeaf 1 1 q22)
   have q263 := HeckeWeil.Money.payRight _ _ _ q259 _ (HeckeWeil.Money.payLeft _ _ _ q249 _ q262)
   let q264 := HeckeWeil.Money.scale 2 q22
   let q265 := q264 + q261
   have q266 := HeckeWeil.Money.payLeft _ _ _ (q265 + q249) _ (@HeckeWeil.Money.payRight 1 _ _ q253 q29 (@HeckeWeil.Money.payLeft 1 _ _ q254 q29 (@HeckeWeil.Money.payLeaf 3 1 q29)))
   let q268 := HeckeWeil.Money.scale 4 q29
   have q269 := HeckeWeil.Money.payRight _ _ _ (q253 + (q268 + q254)) _ (@HeckeWeil.Money.payRight 1 _ q249 q265 q32 (@HeckeWeil.Money.payLeft 1 _ _ q246 q32 (@HeckeWeil.Money.payLeaf 0 1 q32)))
   let q270 := q268 + HeckeWeil.Money.scale 1 q30
   let q271 := HeckeWeil.Money.scale 0 q32
   let q272 := q271 + q246
   have q273 := HeckeWeil.Money.payLeft _ _ _ q272 _ (@HeckeWeil.Money.payRight 1 q261 _ q264 q31 (@HeckeWeil.Money.payLeaf 0 1 q31))
   have q274 := HeckeWeil.Money.payRight _ _ _ (q253 + q270) _ q273
   have q275 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q30 (@HeckeWeil.Money.payRight 1 _ _ q253 q30 (@HeckeWeil.Money.payRight 1 q254 _ q268 q30 (HeckeWeil.Money.payLeaf 0 1 q30)))) q274
   let q277 := HeckeWeil.Money.scale 1 q19 + q270
   have q278 := HeckeWeil.Money.payRight _ _ _ (q264 + HeckeWeil.Money.scale 1 q31) _ (@HeckeWeil.Money.payRight 1 q246 _ q271 q50 (@HeckeWeil.Money.payLeaf 4 1 q50))
   have q281 := HeckeWeil.Money.payRight _ _ _ q277 _ (@HeckeWeil.Money.payRight 1 _ _ q248 q50 (@HeckeWeil.Money.payRight 1 _ _ q271 q50 (@HeckeWeil.Money.payLeaf 5 1 q50)))
   have q283 := HeckeWeil.Money.payRight _ _ _ q277 _ (@HeckeWeil.Money.payRight 2 _ _ q248 q50 (@HeckeWeil.Money.payRight 2 _ _ q271 q50 (@HeckeWeil.Money.payLeaf 6 2 q50)))
   have q285 := HeckeWeil.Money.payRight _ _ _ q277 _ (@HeckeWeil.Money.payRight 4 q272 _ q248 q50 (@HeckeWeil.Money.payRight 4 q246 _ q271 q50 (@HeckeWeil.Money.payLeaf 4 4 q50)))
   let q286 := q271 + HeckeWeil.Money.scale 8 q50
   have q287 := HeckeWeil.Money.payScale 1 4 (q277 + (q248 + q272)) (q277 + (q248 + q286)) q50 q285
   have q288 := HeckeWeil.Money.payRight _ _ _ q248 _ (@HeckeWeil.Money.payLeft 1 q271 _ q246 q32 (@HeckeWeil.Money.payLeaf 0 1 q32))
   have q290 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q30) _ (HeckeWeil.Money.payLeaf 2 2 q29)
   have q291 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q19) _ q290
   have q296 := fun (q239 : q30 = q30) (q240 : q31 = q31) (q241 : q32 = q32) (q242 : q19 ≤ q50) (q243 : q22 ≤ q50) (q244 : 0 < q50) (q245 : q246 < q32) => have q258 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q250 _ q252) q257 (HeckeWeil.Money.weakenEq _ _ q239) :); have q267 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q260 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q263 q266) (HeckeWeil.Money.weakenEq _ _ q240) :);
     have q276 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q269 q275 (HeckeWeil.Money.weakenEq _ _ q241) :); have q279 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q19 (@HeckeWeil.Money.payLeft 1 _ q253 q270 q19
     (@HeckeWeil.Money.payLeaf 1 1 q19))) (HeckeWeil.Money.payRight _ _ _ q277 _ q278) q242 :); have q280 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q258 q267) (HeckeWeil.Money.stepLL _ _ _ q276 q279) :);
     have q282 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q277 q22 (@HeckeWeil.Money.payLeft 1 q248 _ _ q22 (@HeckeWeil.Money.payLeft 1 _ q264 _ q22 (HeckeWeil.Money.payLeaf 1 1 q22)))) q281 q243 :);
     have q284 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 2 _) q283 q244 :); have q289 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q287 (HeckeWeil.Money.payRight _ _ _ q277 _ q288) q245 :); have q295 := (fun
     (q247 : q29 ≤ 0) => have q292 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q250 _ q291) (@HeckeWeil.Money.payZero 2 _) q247 :); have q293 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q282 q284)
     (HeckeWeil.Money.stepTL _ _ _ q289 q292) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q280 q293) :) :); (HeckeWeil.Money.refuteLe _ _ q295 :)
   have q297 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q35) (HeckeWeil.Money.NormLemma.qp_nat 51)
   have q298 := HeckeWeil.Money.NormLemma.tr _ _ _ q297 (HeckeWeil.Money.NormLemma.rpnat q35 51)
   have q299 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q35 (Nat.cast (OfNat.ofNat (nat_lit 52)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 52) q298
   have q300 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q299 (HeckeWeil.Money.NormLemma.rr s)
   have q301 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q19) q300
   have q302 := HeckeWeil.Money.Translate.yes _ _ q301 (@And.right _ _ h₀)
   let q304 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q51
   have q309 := fun (q303 : q304 < q33) (q305 : 0 < q32) => have q308 := (fun (q306 : q32 ≤ q246) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q32 q33 (@HeckeWeil.Money.Bridge.right q32) _ q246 q304
     (@HeckeWeil.Money.Bridge.dyadic _ q50 q51 (@HeckeWeil.Money.Bridge.right q50) 2) q305 q306) q303 :); (HeckeWeil.Money.refuteLe _ _ q308 :)
   let q311 := q32 * g
   let q312 := HeckeWeil.Money.NormLemma.qp 1 0 * q311
   let q313 := q312 + q14
   let q314 := Real.log q313
   let q315 := Real.log q312
   let q317 := Real.log q311
   let q321 := q55 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q326 := q35 ^ 100
   let q327 := q326 * a
   let q328 := Real.log q327
   let q329 := Real.log q326
   let q331 := q35 ^ 40 * a
   let q332 := Real.log q331
   let q333 := Real.log (q35 ^ 40)
   let q335 := q327⁻¹
   let q336 := q335 * q313
   let q337 := Real.log q336
   let q338 := Real.log q335
   let q339 := q338 + q314
   let q341 := Real.log (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 * s)
   let q343 := Real.log (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) + Real.log s
   let q345 := HeckeWeil.Money.NormLemma.qp 1 0 * q331
   let q346 := Real.log q345
   let q364 := HeckeWeil.Money.scale 887296 q338
   let q365 := HeckeWeil.Money.scale 887296 q317
   let q366 := q364 + q365
   let q367 := HeckeWeil.Money.scale 887296 q33 + HeckeWeil.Money.scale 887296 (Real.log g)
   let q368 := q366 + q367
   let q369 := HeckeWeil.Money.scale 887296 q328 + HeckeWeil.Money.scale 887296 (Real.log a)
   let q370 := HeckeWeil.Money.scale 887296 q329
   have q371 := HeckeWeil.Money.payRight _ _ _ q370 _ (HeckeWeil.Money.payLeaf 0 88729600 q40)
   have q372 := HeckeWeil.Money.payLeft _ _ _ q368 _ (HeckeWeil.Money.payLeft _ _ _ q369 _ q371)
   let q373 := HeckeWeil.Money.scale 7098368 q45
   let q374 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q373
   let q375 := HeckeWeil.Money.scale 887296 q341
   let q376 := HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 887296
     (Real.log s)
   let q377 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565803880117 (Real.log 1) + q375 + q376
   let q378 := HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q374 + q377
   let q379 := HeckeWeil.Money.scale 887296 q315
   let q380 := HeckeWeil.Money.scale 887296 q337
   let q381 := q379 + q380
   let q382 := HeckeWeil.Money.scale 887296 q314
   let q383 := q382 + HeckeWeil.Money.scale 887296 q36
   let q384 := q381 + q383
   let q385 := HeckeWeil.Money.scale 887296 q51
   let q386 := q385 + HeckeWeil.Money.scale 887296 q333
   let q387 := HeckeWeil.Money.scale 887296 q332
   let q388 := q387 + HeckeWeil.Money.scale 887296 q346
   let q389 := q386 + q388
   let q390 := q384 + q389
   let q391 := HeckeWeil.Money.scale 7098368 q53
   let q392 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 q56
   let q393 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 q55 + q392
   let q394 := q391 + HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565802992821 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q393
   let q395 := q394 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 177459200
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))
   let q396 := q390 + q395
   have q397 := HeckeWeil.Money.payLeft _ _ _ q396 _ (HeckeWeil.Money.payRight _ _ _ q378 _ q372)
   let q398 := q370 + HeckeWeil.Money.scale 88729600 q40 + q369
   let q399 := q398 + q368
   let q400 := q378 + q399 + q396
   have q401 := HeckeWeil.Money.payScale 887296 100 (q378 + (q370 + q63 + q369 + q368) + q396) q400 q40 q397
   have q402 := HeckeWeil.Money.payLeft _ _ _ q368 _ (@HeckeWeil.Money.payLeft 887296 _ _ q369 q329 (@HeckeWeil.Money.payLeft 887296 q370 _ q63 q329 (@HeckeWeil.Money.payLeaf 887296 887296 q329)))
   have q403 := HeckeWeil.Money.payLeft _ _ _ q396 _ (HeckeWeil.Money.payRight _ _ _ q378 _ q402)
   let q405 := HeckeWeil.Money.scale 1774592 q329
   let q406 := q405 + q63
   have q407 := HeckeWeil.Money.payRight _ _ _ (q406 + q369) _ (@HeckeWeil.Money.payLeft 887296 _ q366 q367 q338 (@HeckeWeil.Money.payLeft 887296 _ q364 q365 q338 (@HeckeWeil.Money.payLeaf 0 887296 q338)))
   have q408 := HeckeWeil.Money.payLeft _ _ _ q396 _ (HeckeWeil.Money.payRight _ _ _ q378 _ q407)
   let q409 := HeckeWeil.Money.scale 0 q338
   let q410 := q409 + q365 + q367
   have q411 := HeckeWeil.Money.payLeft _ _ _ q410 _ (@HeckeWeil.Money.payRight 887296 _ q369 q406 q328 (@HeckeWeil.Money.payLeft 887296 _ _ _ q328 (@HeckeWeil.Money.payLeaf 0 887296 q328)))
   have q412 := HeckeWeil.Money.payLeft _ _ _ q396 _ (HeckeWeil.Money.payRight _ _ _ q378 _ q411)
   have q414 := HeckeWeil.Money.payLeft _ _ _ q389 _ (@HeckeWeil.Money.payRight 887296 _ q383 q381 q36 (@HeckeWeil.Money.payRight 887296 _ _ q382 q36 (@HeckeWeil.Money.payLeaf 0 887296 q36)))
   let q415 := HeckeWeil.Money.scale 0 q328
   let q416 := q415 + HeckeWeil.Money.scale 887296 (Real.log a)
   let q417 := q378 + (q406 + q416 + q410)
   have q418 := HeckeWeil.Money.payRight _ _ _ q417 _ (HeckeWeil.Money.payLeft _ _ _ q395 _ q414)
   have q419 := HeckeWeil.Money.payLeft _ _ _ q410 _ (@HeckeWeil.Money.payLeft 46139392 q406 _ q416 q40 (@HeckeWeil.Money.payRight 46139392 q63 _ q405 q40 (@HeckeWeil.Money.payLeaf 0 46139392 q40)))
   let q420 := q382 + HeckeWeil.Money.scale 0 q36
   let q421 := q381 + q420
   let q422 := q421 + q389 + q395
   have q423 := HeckeWeil.Money.payLeft _ _ _ q422 _ (HeckeWeil.Money.payRight _ _ _ q378 _ q419)
   let q424 := q378 + (q405 + HeckeWeil.Money.scale 46139392 q40 + q416 + q410)
   have q425 := HeckeWeil.Money.payScale 887296 52 (q417 + q422) (q424 + q422) q40 q423
   have q428 := HeckeWeil.Money.payRight _ _ _ q421 _ (@HeckeWeil.Money.payLeft 887296 _ q386 q388 q333 (@HeckeWeil.Money.payRight 887296 _ _ q385 q333 (@HeckeWeil.Money.payLeaf 0 887296 q333)))
   have q429 := HeckeWeil.Money.payRight _ _ _ q424 _ (HeckeWeil.Money.payLeft _ _ _ q395 _ q428)
   have q430 := HeckeWeil.Money.payLeft _ _ _ q410 _ (@HeckeWeil.Money.payLeft 35491840 _ _ q416 q40 (@HeckeWeil.Money.payRight 35491840 _ _ q405 q40 (@HeckeWeil.Money.payLeaf 46139392 35491840 q40)))
   let q431 := q385 + HeckeWeil.Money.scale 0 q333
   let q432 := q421 + (q431 + q388)
   let q433 := q432 + q395
   have q434 := HeckeWeil.Money.payLeft _ _ _ q433 _ (HeckeWeil.Money.payRight _ _ _ q378 _ q430)
   let q435 := q405 + HeckeWeil.Money.scale 81631232 q40 + q416
   let q436 := q435 + q410
   let q437 := q378 + q436 + q433
   have q438 := HeckeWeil.Money.payScale 887296 40 (q424 + q433) q437 q40 q434
   have q440 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q441 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q440
   have q442 := HeckeWeil.Money.payLeft _ _ _ q377 _ (HeckeWeil.Money.payLeft _ _ _ q374 _ q441)
   have q443 := HeckeWeil.Money.payLeft _ _ _ q433 _ (HeckeWeil.Money.payLeft _ _ _ q436 _ q442)
   let q444 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q374
   let q445 := q444 + q377 + q436
   let q446 := q445 + q433
   have q447 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616503808 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q446 q437 1 q443
   have q448 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q449 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 1) _ q448
   have q450 := HeckeWeil.Money.payLeft _ _ _ q377 _ (HeckeWeil.Money.payLeft _ _ _ q374 _ q449)
   have q451 := HeckeWeil.Money.payLeft _ _ _ q433 _ (HeckeWeil.Money.payLeft _ _ _ q436 _ q450)
   have q452 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616503808 1 q446 (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q374 + q377 + q436 + q433)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q451
   have q454 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808 2415449464315848119017587485406225655616503808 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q455 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q454
   have q456 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 177459200 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))) _ q455
   have q457 := HeckeWeil.Money.payRight _ _ _ q432 _ (HeckeWeil.Money.payRight _ _ _ q394 _ q456)
   have q459 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565803880117 2415449464315848119017587485406225655616503808
     (Real.log 1)
   have q460 := HeckeWeil.Money.payLeft _ _ _ q376 _ (HeckeWeil.Money.payLeft _ _ _ q375 _ q459)
   have q461 := HeckeWeil.Money.payLeft _ _ _ q436 _ (HeckeWeil.Money.payRight _ _ _ q444 _ q460)
   let q462 := q432 + (q394 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 177459200
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))))
   have q465 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999696722409469157698750631345333510648221419496629 887296 (Real.log 1)
   have q466 := HeckeWeil.Money.payLeft _ _ _ q376 _ (HeckeWeil.Money.payLeft _ _ _ q375 _ q465)
   have q467 := HeckeWeil.Money.payLeft _ _ _ q436 _ (HeckeWeil.Money.payRight _ _ _ q444 _ q466)
   let q468 := q432 + (q394 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 1774592 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 177459200
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))))
   have q469 := HeckeWeil.Money.payLeaf 887296 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q470 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q469
   have q471 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 177459200 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))) _ q470
   have q472 := HeckeWeil.Money.payRight _ _ _ q432 _ (HeckeWeil.Money.payRight _ _ _ q394 _ q471)
   let q473 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999696722409469157698750631345333510648221420383925 (Real.log 1) + q375
   let q474 := q473 + q376
   have q475 := HeckeWeil.Money.payRight _ _ _ (q444 + q474 + q436) _ q472
   have q476 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q468 _ q467) (HeckeWeil.Money.payNeg _ _ _ _ q475)
   have q477 := HeckeWeil.Money.payLeaf 887296 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))
   have q478 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 887296 (Real.log s)) _ q477
   have q479 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999696722409469157698750631345333510648221419496629
     (Real.log 1) + q375) _ q478
   have q480 := HeckeWeil.Money.payLeft _ _ _ q436 _ (HeckeWeil.Money.payRight _ _ _ q444 _ q479)
   have q482 := HeckeWeil.Money.payLeaf 177459200 177459200 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q483 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))) _ q482
   have q484 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q483
   have q485 := HeckeWeil.Money.payRight _ _ _ q432 _ (HeckeWeil.Money.payRight _ _ _ q394 _ q484)
   let q486 := HeckeWeil.Money.scale 1774592 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 887296
     (Real.log s)
   let q487 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999696722409469157698750631345333510648221419496629 (Real.log 1) + q375 + q486
   let q488 := q444 + q487 + q436
   let q489 := q432 + (q394 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 354918400
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))))
   let q490 := q488 + q489
   have q491 := HeckeWeil.Money.payScale 887296 200 (q488 + q462) q490 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q488 _ q485)
   have q492 := HeckeWeil.Money.payLeaf 887296 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))
   have q493 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 354918400 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q492
   have q494 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q493
   have q495 := HeckeWeil.Money.payRight _ _ _ q432 _ (HeckeWeil.Money.payRight _ _ _ q394 _ q494)
   have q496 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q491 (HeckeWeil.Money.payRight _ _ _ q488 _ q495)
   have q498 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000 177459200 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q499 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q373 _ q498)
   have q500 := HeckeWeil.Money.payLeft _ _ _ q436 _ (HeckeWeil.Money.payLeft _ _ _ q487 _ q499)
   let q501 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485486899200
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q373)
   have q502 := HeckeWeil.Money.payScale 887296 200 q490 (q501 + q487 + q436 + q489) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q489 _ q500)
   have q503 := HeckeWeil.Money.payLeft _ _ _ q489 _ (@HeckeWeil.Money.payLeft 887296 _ _ q436 _ (@HeckeWeil.Money.payRight 887296 q487 _ q501 _ (@HeckeWeil.Money.payLeft 887296 _ q473 q486 _ (HeckeWeil.Money.payLeft _ _ _ q375 _ q465))))
   let q505 := q473 + q486
   have q506 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485486899200 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 7098368 q45)
   have q507 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q506
   have q508 := HeckeWeil.Money.payLeft _ _ _ q436 _ (HeckeWeil.Money.payLeft _ _ _ q505 _ q507)
   have q509 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565802992821 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 7098368 7098368 q53)
   have q510 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 354918400
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q393 _ q509)
   let q511 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485486899200
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q165) + q505 + q436
   have q512 := HeckeWeil.Money.payRight _ _ _ q511 _ (HeckeWeil.Money.payRight _ _ _ q432 _ q510)
   have q515 := HeckeWeil.Money.payRight _ _ _ q421 _ (@HeckeWeil.Money.payRight 887296 _ q388 q431 q346 (@HeckeWeil.Money.payRight 887296 _ _ q387 q346 (@HeckeWeil.Money.payLeaf 0 887296 q346)))
   let q516 := HeckeWeil.Money.scale 14196736 q53
   let q517 := q516 + HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565802992821 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q393 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 354918400
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))
   have q518 := HeckeWeil.Money.payRight _ _ _ q511 _ (HeckeWeil.Money.payLeft _ _ _ q517 _ q515)
   have q519 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485486899200 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q520 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q165 _ q519)
   have q521 := HeckeWeil.Money.payLeft _ _ _ q436 _ (HeckeWeil.Money.payLeft _ _ _ q505 _ q520)
   let q522 := HeckeWeil.Money.scale 0 q346
   let q523 := q387 + q522
   have q524 := HeckeWeil.Money.payLeft _ _ _ (q421 + (q431 + q523) + q517) _ q521
   have q525 := HeckeWeil.Money.payRight _ _ _ q421 _ (@HeckeWeil.Money.payRight 887296 q523 _ q431 q332 (@HeckeWeil.Money.payLeft 887296 q387 _ q522 q332 (@HeckeWeil.Money.payLeaf 887296 887296 q332)))
   let q526 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485487786496
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q165)
   have q527 := HeckeWeil.Money.payRight _ _ _ (q526 + q505 + q436) _ (HeckeWeil.Money.payLeft _ _ _ q517 _ q525)
   have q529 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log s)) _ q477
   have q530 := HeckeWeil.Money.payRight _ _ _ q526 _ (HeckeWeil.Money.payRight _ _ _ q473 _ q529)
   let q531 := q431 + (HeckeWeil.Money.scale 1774592 q332 + q522)
   let q532 := q421 + q531 + q517
   have q533 := HeckeWeil.Money.payLeft _ _ _ q532 _ (HeckeWeil.Money.payLeft _ _ _ q436 _ q530)
   have q534 := HeckeWeil.Money.payRight _ _ _ q526 _ (@HeckeWeil.Money.payRight 887296 _ q486 q473 _ (@HeckeWeil.Money.payRight 887296 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 887296 _)))
   have q535 := HeckeWeil.Money.payLeft _ _ _ q532 _ (HeckeWeil.Money.payLeft _ _ _ q436 _ q534)
   have q536 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999696722409469157698750631345333510648221420383925 (Real.log 1)) _
     (HeckeWeil.Money.payLeaf 887296 887296 q341)
   have q537 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0
     (Real.log s)) _ q536
   have q538 := HeckeWeil.Money.payLeft _ _ _ q436 _ (HeckeWeil.Money.payRight _ _ _ q526 _ q537)
   have q540 := HeckeWeil.Money.payLeft _ _ _ q531 _ (@HeckeWeil.Money.payLeft 887296 _ q381 q420 q337 (@HeckeWeil.Money.payRight 887296 _ q380 q379 q337 (@HeckeWeil.Money.payLeaf 0 887296 q337)))
   let q541 := HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999696722409469157698750631345333510648221420383925 (Real.log 1) + HeckeWeil.Money.scale 1774592 q341
   let q542 := q526 + (q541 + (HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 0
     (Real.log s)))
   have q543 := HeckeWeil.Money.payRight _ _ _ (q542 + q436) _ (HeckeWeil.Money.payLeft _ _ _ q517 _ q540)
   have q544 := HeckeWeil.Money.payRight _ _ _ q435 _ (@HeckeWeil.Money.payLeft 887296 _ q366 q367 q338 (@HeckeWeil.Money.payLeft 887296 q409 q364 q365 q338 (@HeckeWeil.Money.payLeaf 0 887296 q338)))
   let q545 := HeckeWeil.Money.scale 0 q337
   let q546 := q379 + q545
   have q547 := HeckeWeil.Money.payLeft _ _ _ (q546 + q420 + q531 + q517) _ (HeckeWeil.Money.payRight _ _ _ q542 _ q544)
   have q548 := HeckeWeil.Money.payLeft _ _ _ q531 _ (@HeckeWeil.Money.payRight 887296 q420 _ q546 q314 (@HeckeWeil.Money.payLeft 887296 q382 _ _ q314 (@HeckeWeil.Money.payLeaf 887296 887296 q314)))
   let q549 := q542 + (q435 + q368)
   have q550 := HeckeWeil.Money.payRight _ _ _ q549 _ (HeckeWeil.Money.payLeft _ _ _ q517 _ q548)
   let q552 := HeckeWeil.Money.scale 1774592 q314
   let q553 := q546 + (q552 + HeckeWeil.Money.scale 0 q36)
   have q554 := HeckeWeil.Money.payRight _ _ _ q553 _ (@HeckeWeil.Money.payRight 887296 q523 _ q431 q332 (@HeckeWeil.Money.payLeft 887296 q387 _ q522 q332 (@HeckeWeil.Money.payLeaf 887296 887296 q332)))
   have q555 := HeckeWeil.Money.payRight _ _ _ q549 _ (HeckeWeil.Money.payLeft _ _ _ q517 _ q554)
   have q556 := HeckeWeil.Money.payLeft _ _ _ q523 _ (@HeckeWeil.Money.payRight 887296 _ _ q385 q333 (@HeckeWeil.Money.payLeaf 0 887296 q333))
   have q557 := HeckeWeil.Money.payLeft _ _ _ q517 _ (HeckeWeil.Money.payRight _ _ _ q553 _ q556)
   have q558 := HeckeWeil.Money.payLeaf 887296 887296 (Real.log a)
   have q559 := HeckeWeil.Money.payRight _ _ _ (q405 + HeckeWeil.Money.scale 81631232 q40) _ (HeckeWeil.Money.payRight _ _ _ q415 _ q558)
   have q560 := HeckeWeil.Money.payRight _ _ _ q542 _ (HeckeWeil.Money.payLeft _ _ _ q368 _ q559)
   let q561 := q553 + (q386 + q523) + q517
   have q562 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q549 _ q557) (HeckeWeil.Money.payLeft _ _ _ q561 _ q560)
   have q566 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81631232 q40) _ (HeckeWeil.Money.payLeaf 887296 887296 q329)
   have q567 := HeckeWeil.Money.payLeft _ _ _ q368 _ (HeckeWeil.Money.payLeft _ _ _ q416 _ q566)
   have q568 := HeckeWeil.Money.payLeft _ _ _ q561 _ (HeckeWeil.Money.payRight _ _ _ q542 _ q567)
   have q569 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q568 (HeckeWeil.Money.payLeft _ _ _ q561 _ q560)
   have q570 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 887296 (Real.log a)) _ (HeckeWeil.Money.payLeaf 0 887296 q328)
   have q571 := HeckeWeil.Money.payRight _ _ _ (q370 + HeckeWeil.Money.scale 81631232 q40) _ q570
   have q572 := HeckeWeil.Money.payRight _ _ _ q542 _ (HeckeWeil.Money.payLeft _ _ _ q368 _ q571)
   have q574 := HeckeWeil.Money.payRight _ _ _ q553 _ (@HeckeWeil.Money.payLeft 887296 _ q386 q523 q51 (@HeckeWeil.Money.payLeft 887296 _ q385 _ q51 (@HeckeWeil.Money.payLeaf 0 887296 q51)))
   let q575 := q370 + HeckeWeil.Money.scale 81631232 q40 + q369
   let q576 := q575 + q368
   let q577 := q542 + q576
   have q578 := HeckeWeil.Money.payRight _ _ _ q577 _ (HeckeWeil.Money.payLeft _ _ _ q517 _ q574)
   let q579 := HeckeWeil.Money.scale 0 q51 + HeckeWeil.Money.scale 887296 q333
   let q580 := q579 + q523
   have q581 := HeckeWeil.Money.payLeft _ _ _ q580 _ (@HeckeWeil.Money.payRight 887296 _ _ q546 q36 (@HeckeWeil.Money.payRight 887296 _ _ q552 q36 (@HeckeWeil.Money.payLeaf 0 887296 q36)))
   have q582 := HeckeWeil.Money.payRight _ _ _ q577 _ (HeckeWeil.Money.payLeft _ _ _ q517 _ q581)
   have q583 := HeckeWeil.Money.payRight _ _ _ q526 _ (@HeckeWeil.Money.payRight 887296 _ q376 q541 _ (@HeckeWeil.Money.payRight 887296 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 887296 _)))
   let q584 := q552 + HeckeWeil.Money.scale 887296 q36
   let q585 := q546 + q584 + q580
   have q586 := HeckeWeil.Money.payLeft _ _ _ (q585 + q517) _ (HeckeWeil.Money.payLeft _ _ _ q576 _ q583)
   have q588 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910186489013 2415449464315848119017587485406225655616503808
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q589 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 q55 + HeckeWeil.Money.scale 0 q56) _ (HeckeWeil.Money.payRight _ _ _ q516 _ q588)
   have q590 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 354918400
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))) _ q589
   let q591 := q541 + q376
   let q592 := q526 + q591
   let q593 := q592 + q576
   have q594 := HeckeWeil.Money.payRight _ _ _ q593 _ (HeckeWeil.Money.payRight _ _ _ q585 _ q590)
   have q595 := HeckeWeil.Money.payLeaf 0 2415449464315848119017587485406225655616503808 q56
   have q596 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 q55) _ q595
   have q597 := HeckeWeil.Money.payRight _ _ _ (q516 + HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565802992821 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q596
   have q598 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 354918400
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))) _ q597
   have q599 := HeckeWeil.Money.payRight _ _ _ q593 _ (HeckeWeil.Money.payRight _ _ _ q585 _ q598)
   let q600 := q516 + HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910186489013 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q601 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808 2415449464315848119017587485406225655616503808 q55
   have q602 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q56) _ q601
   have q603 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 354918400
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))) _ (HeckeWeil.Money.payRight _ _ _ q600 _ q602)
   have q604 := HeckeWeil.Money.payRight _ _ _ q593 _ (HeckeWeil.Money.payRight _ _ _ q585 _ q603)
   have q606 := HeckeWeil.Money.payRight _ _ _ q575 _ (@HeckeWeil.Money.payLeft 887296 _ q366 q367 q317 (@HeckeWeil.Money.payRight 887296 _ q365 q364 q317 (@HeckeWeil.Money.payLeaf 0 887296 q317)))
   let q607 := HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616 q55
   let q608 := q600 + (q607 + HeckeWeil.Money.scale 0 q56)
   let q609 := q608 + (HeckeWeil.Money.scale 4830898928631696238035174970812451311233007616 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 354918400
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))
   let q610 := q585 + q609
   have q611 := HeckeWeil.Money.payLeft _ _ _ q610 _ (HeckeWeil.Money.payRight _ _ _ q592 _ q606)
   have q612 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 887296 (Real.log g)) _ (HeckeWeil.Money.payLeaf 887296 887296 q33)
   have q613 := HeckeWeil.Money.payRight _ _ _ (q364 + HeckeWeil.Money.scale 0 q317) _ q612
   have q614 := HeckeWeil.Money.payRight _ _ _ q592 _ (HeckeWeil.Money.payRight _ _ _ q575 _ q613)
   have q615 := HeckeWeil.Money.payLeaf 887296 887296 (Real.log g)
   let q616 := HeckeWeil.Money.scale 1774592 q33
   have q617 := HeckeWeil.Money.payRight _ _ _ (q364 + HeckeWeil.Money.scale 0 q317) _ (HeckeWeil.Money.payRight _ _ _ q616 _ q615)
   have q618 := HeckeWeil.Money.payRight _ _ _ q592 _ (HeckeWeil.Money.payRight _ _ _ q575 _ q617)
   have q619 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q610 _ q614) (HeckeWeil.Money.payLeft _ _ _ q610 _ q618)
   have q622 := HeckeWeil.Money.payLeft _ _ _ q580 _ (@HeckeWeil.Money.payLeft 887296 _ q546 q584 q315 (@HeckeWeil.Money.payLeft 887296 _ q379 q545 q315 (@HeckeWeil.Money.payLeaf 0 887296 q315)))
   let q623 := q616 + HeckeWeil.Money.scale 1774592 (Real.log g)
   let q624 := q575 + (q364 + HeckeWeil.Money.scale 0 q317 + q623)
   have q625 := HeckeWeil.Money.payRight _ _ _ (q592 + q624) _ (HeckeWeil.Money.payLeft _ _ _ q609 _ q622)
   have q626 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485487786496 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q627 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q165 _ q626)
   have q628 := HeckeWeil.Money.payLeft _ _ _ q624 _ (HeckeWeil.Money.payLeft _ _ _ q591 _ q627)
   let q629 := HeckeWeil.Money.scale 0 q315
   let q630 := q629 + q545 + q584
   let q631 := q630 + q580
   let q632 := q631 + q609
   have q633 := HeckeWeil.Money.payRight _ _ _ q575 _ (@HeckeWeil.Money.payLeft 887296 _ q366 q623 q317 (@HeckeWeil.Money.payRight 887296 _ q365 q364 q317 (@HeckeWeil.Money.payLeaf 0 887296 q317)))
   let q634 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485488673792
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q165) + q591
   have q635 := HeckeWeil.Money.payLeft _ _ _ q632 _ (HeckeWeil.Money.payRight _ _ _ q634 _ q633)
   have q636 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q632 _ q628) q635
   have q638 := HeckeWeil.Money.payLeaf 179233792 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q639 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q165 _ q638)
   let q640 := q575 + (q366 + q623)
   have q641 := HeckeWeil.Money.payLeft _ _ _ q640 _ (HeckeWeil.Money.payLeft _ _ _ q591 _ q639)
   let q642 := HeckeWeil.Money.scale 179233792 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q165
   let q643 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q642 + q591 + q640 + q632
   have q644 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485309440000000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944 10000 q643 (q634 + q640 + q632) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q632 _ q641)
   have q645 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1
   have q646 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q645
   have q647 := HeckeWeil.Money.payLeft _ _ _ q591 _ (HeckeWeil.Money.payLeft _ _ _ q642 _ q646)
   have q648 := HeckeWeil.Money.payLeft _ _ _ q632 _ (HeckeWeil.Money.payLeft _ _ _ q640 _ q647)
   let q649 := HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000004830898928631696238035174970812451311233007616 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q642
   let q650 := q649 + q591
   let q651 := q650 + q640
   have q652 := HeckeWeil.Money.payScale 3484491437270409865864955980101306485309440000000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944 6932 q643 (q651 + q632) 1 q648
   have q654 := HeckeWeil.Money.payRight _ _ _ q651 _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616503808 _ q609 q631 _ (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616503808 _ _ q608 _
     (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616503808 _ _ _ _ q455)))
   have q655 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 354918400
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))) _
     (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616503808 _ _ q600 q56 (@HeckeWeil.Money.payRight 2415449464315848119017587485406225655616503808 _ q392 q607 q56 q595))
   have q656 := HeckeWeil.Money.payRight _ _ _ q651 _ (HeckeWeil.Money.payRight _ _ _ q631 _ q655)
   let q657 := q607 + q392
   let q658 := q600 + q657 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 354918400
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))
   have q659 := HeckeWeil.Money.payLeft _ _ _ (q631 + q658) _ (@HeckeWeil.Money.payRight 887296 _ q640 q650 _ (@HeckeWeil.Money.payRight 887296 _ _ q575 _ (@HeckeWeil.Money.payRight 887296 _ q623 q366 _
     (HeckeWeil.Money.payRight _ _ _ q616 _ q615))))
   have q660 := HeckeWeil.Money.payRight _ _ _ q579 _ (@HeckeWeil.Money.payRight 887296 q522 _ q387 q346 (@HeckeWeil.Money.payLeaf 0 887296 q346))
   have q661 := HeckeWeil.Money.payLeft _ _ _ q658 _ (HeckeWeil.Money.payRight _ _ _ q630 _ q660)
   let q662 := q366 + (q616 + HeckeWeil.Money.scale 887296 (Real.log g))
   let q663 := q650 + (q575 + q662)
   let q667 := q579 + q388
   let q668 := q630 + q667
   have q669 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 354918400
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))) _
     (@HeckeWeil.Money.payLeft 7098368 _ q600 q657 q53 (@HeckeWeil.Money.payLeft 7098368 q391 q516 _ q53 (HeckeWeil.Money.payLeaf 7098368 7098368 q53)))
   have q670 := HeckeWeil.Money.payRight _ _ _ q663 _ (HeckeWeil.Money.payRight _ _ _ q668 _ q669)
   have q671 := HeckeWeil.Money.payLeft _ _ _ q662 _ (@HeckeWeil.Money.payLeft 7098368 _ _ q369 q40 (@HeckeWeil.Money.payRight 7098368 _ _ q370 q40 (@HeckeWeil.Money.payLeaf 81631232 7098368 q40)))
   let q672 := q391 + HeckeWeil.Money.scale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910186489013 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q657 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 354918400
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))
   let q673 := q668 + q672
   have q674 := HeckeWeil.Money.payLeft _ _ _ q673 _ (HeckeWeil.Money.payRight _ _ _ q650 _ q671)
   have q675 := HeckeWeil.Money.payRight _ _ _ q649 _ (HeckeWeil.Money.payLeft _ _ _ q376 _ q536)
   let q676 := q398 + q662
   have q677 := HeckeWeil.Money.payLeft _ _ _ q673 _ (HeckeWeil.Money.payLeft _ _ _ q676 _ q675)
   have q678 := HeckeWeil.Money.payLeft _ _ _ q667 _ (@HeckeWeil.Money.payLeft 887296 _ _ q584 q337 (@HeckeWeil.Money.payRight 887296 q545 q380 q629 q337 (@HeckeWeil.Money.payLeaf 0 887296 q337)))
   let q679 := q649 + q474 + q676
   have q680 := HeckeWeil.Money.payRight _ _ _ q679 _ (HeckeWeil.Money.payLeft _ _ _ q672 _ q678)
   have q682 := HeckeWeil.Money.payLeaf 0 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910186489013 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q683 := HeckeWeil.Money.payLeft _ _ _ q657 _ (HeckeWeil.Money.payRight _ _ _ q391 _ q682)
   have q684 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 354918400
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))) _ q683
   let q685 := q629 + q380
   let q686 := q685 + q584 + q667
   have q687 := HeckeWeil.Money.payRight _ _ _ q679 _ (HeckeWeil.Money.payRight _ _ _ q686 _ q684)
   have q688 := HeckeWeil.Money.payRight _ _ _ q649 _ (@HeckeWeil.Money.payLeft 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910186489013 q473 _ q376 _
     (@HeckeWeil.Money.payLeft 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910186489013 _ _ q375 _
     (@HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999696722409469157698750631345333510648221420383925 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999691891510540526002512596170362698196910186489013 _)))
   let q689 := q391 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q690 := q686 + (q689 + q657 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 354918400
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))))
   have q691 := HeckeWeil.Money.payLeft _ _ _ q690 _ (HeckeWeil.Money.payLeft _ _ _ q676 _ q688)
   have q692 := HeckeWeil.Money.payRight _ _ _ q689 _ (@HeckeWeil.Money.payLeft 2415449464315848119017587485406225655616503808 _ q607 q392 q55 q601)
   have q693 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 354918400
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))) _ q692
   let q694 := HeckeWeil.Money.scale 309177531432428559234251198131996883919091721216 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q165
   let q695 := HeckeWeil.Money.scale 69689828745408197317299119602026129706188799999999999999999999999999999999999999999999999999999999388613920009683701263227515696208845131606872938 (Real.log 1) + q375 + q376
   let q696 := HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q694 + q695 + q676
   have q697 := HeckeWeil.Money.payRight _ _ _ q696 _ (HeckeWeil.Money.payRight _ _ _ q686 _ q693)
   have q698 := HeckeWeil.Money.payLeaf 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 2415449464315848119017587485406225655616503808 1
   have q699 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q698
   have q700 := HeckeWeil.Money.payLeft _ _ _ q695 _ (HeckeWeil.Money.payLeft _ _ _ q694 _ q699)
   have q701 := HeckeWeil.Money.payLeft _ _ _ q690 _ (HeckeWeil.Money.payLeft _ _ _ q676 _ q700)
   have q702 := HeckeWeil.Money.payLeaf 179233792 309177531432428559234251198131996883918912487424 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q703 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000004830898928631696238035174970812451311233007616 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q165 _ q702)
   have q704 := HeckeWeil.Money.payLeft _ _ _ q676 _ (HeckeWeil.Money.payLeft _ _ _ q695 _ q703)
   let q705 := q649 + q695 + q676 + q690
   have q706 := HeckeWeil.Money.payScale 2415449464315848119017587485406225655616503808 128 q705
     (HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000004830898928631696238035174970812451311233007616 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q694 + q695 + q676 + q690) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q690 _ q704)
   have q707 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q697 q701) (HeckeWeil.Money.payNeg _ _ _ _ q706)
   let q708 := q686 + (q689 + q393 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 354918400
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))))
   have q709 := HeckeWeil.Money.payScale 7098368 340282366920938463463374607431768211456 (q696 + q708) q705 q321 q707
   have q710 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 309177531432428559234251198131996883919091721216 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 7098368 q45)
   have q711 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q710
   have q712 := HeckeWeil.Money.payLeft _ _ _ q676 _ (HeckeWeil.Money.payLeft _ _ _ q695 _ q711)
   let q715 := HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 309177531432428559234251198131996883919091721216 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q373)
   have q716 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565803880117 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565802992821
     (Real.log 1)
   have q717 := HeckeWeil.Money.payLeft _ _ _ q376 _ (HeckeWeil.Money.payLeft _ _ _ q375 _ q716)
   have q718 := HeckeWeil.Money.payLeft _ _ _ q676 _ (HeckeWeil.Money.payRight _ _ _ q715 _ q717)
   have q719 := HeckeWeil.Money.payLeaf 309177531432428559234251198131996883919091721216 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565802992821
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q720 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q373 _ q719)
   have q721 := HeckeWeil.Money.payLeft _ _ _ q676 _ (HeckeWeil.Money.payLeft _ _ _ q377 _ q720)
   let q722 := HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306484894714037
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q373) + q377 + q676
   have q723 := HeckeWeil.Money.payScale 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565802992821 1 (q715 + q377 + q676 + q708) (q722 + q708)
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q708 _ q721)
   have q724 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 354918400
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))) _
     (@HeckeWeil.Money.payLeft 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565802992821 q689 _ q393 _
     (@HeckeWeil.Money.payRight 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565802992821 _ _ q391 _
     (@HeckeWeil.Money.payLeaf 0 34844914372704098658649559801013064853094399999999999999999999999999999999999999999999999999999999694306960004841850631613757848104422565802992821 _)))
   have q725 := HeckeWeil.Money.payRight _ _ _ q722 _ (HeckeWeil.Money.payRight _ _ _ q686 _ q724)
   have q727 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 887296 q36) _ (HeckeWeil.Money.payLeaf 887296 887296 q314)
   have q728 := HeckeWeil.Money.payLeft _ _ _ q667 _ (HeckeWeil.Money.payRight _ _ _ q685 _ q727)
   let q729 := q394 + (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 354918400
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))
   have q730 := HeckeWeil.Money.payRight _ _ _ q722 _ (HeckeWeil.Money.payLeft _ _ _ q729 _ q728)
   have q731 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306484894714037 887296 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q732 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q373 _ q731)
   have q733 := HeckeWeil.Money.payLeft _ _ _ q676 _ (HeckeWeil.Money.payLeft _ _ _ q377 _ q732)
   let q734 := q685 + q383 + q667 + q729
   let q735 := HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306484895601333
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q373) + q377
   let q736 := q735 + q676
   have q737 := HeckeWeil.Money.payScale 887296 1 (q722 + q734) (q736 + q734) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q734 _ q733)
   have q738 := HeckeWeil.Money.payLeft _ _ _ q380 _ (HeckeWeil.Money.payLeaf 0 887296 q315)
   have q739 := HeckeWeil.Money.payLeft _ _ _ q667 _ (HeckeWeil.Money.payLeft _ _ _ q383 _ q738)
   have q740 := HeckeWeil.Money.payRight _ _ _ q736 _ (HeckeWeil.Money.payLeft _ _ _ q729 _ q739)
   have q742 := HeckeWeil.Money.payRight _ _ _ q398 _ (@HeckeWeil.Money.payRight 887296 q367 _ q366 q33 q612)
   let q743 := q384 + q667 + q729
   have q744 := HeckeWeil.Money.payLeft _ _ _ q743 _ (HeckeWeil.Money.payRight _ _ _ q735 _ q742)
   have q745 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306484895601333 1774592 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q746 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q373 _ q745)
   have q747 := HeckeWeil.Money.payLeft _ _ _ q399 _ (HeckeWeil.Money.payLeft _ _ _ q377 _ q746)
   let q748 := HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306484897375925
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q373) + q377 + q399
   have q749 := HeckeWeil.Money.payScale 887296 2 (q735 + q399 + q743) (q748 + q743) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q743 _ q747)
   have q750 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 887296 q333) _ (HeckeWeil.Money.payLeaf 0 887296 q51)
   have q751 := HeckeWeil.Money.payRight _ _ _ q384 _ (HeckeWeil.Money.payLeft _ _ _ q388 _ q750)
   have q752 := HeckeWeil.Money.payRight _ _ _ q748 _ (HeckeWeil.Money.payLeft _ _ _ q729 _ q751)
   have q754 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 887296 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q483
   have q755 := HeckeWeil.Money.payRight _ _ _ q390 _ (HeckeWeil.Money.payRight _ _ _ q394 _ q754)
   let q756 := q748 + q396
   have q757 := HeckeWeil.Money.payScale 43325 4096 q756 (q748 + (q390 + q729)) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q748 _ q755)
   have q758 := HeckeWeil.Money.payLeaf 34844914372704098658649559801013064853094400000000000000000000000000000000000000000000000000000000003484491437270409865864955980101306484897375925 412064075 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q759 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000000000000000000000000000000000000000000000000002415449464315848119017587485406225655616503808 1 + HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q373 _ q758)
   have q760 := HeckeWeil.Money.payLeft _ _ _ q399 _ (HeckeWeil.Money.payLeft _ _ _ q377 _ q759)
   have q761 := HeckeWeil.Money.payScale 43325 9511 q756 q400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q396 _ q760)
   have q767 := fun (q310 : q314 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q315) (q316 : q315 = Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q317) (q318 : q317 = q33 + Real.log g)
     (q319 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q320 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q321 ≤ q45)
     (q322 : Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q323 : q55 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q56) (q324 : q51 = q36 + Real.log s) (q325 : q328 = q329 + Real.log a)
     (q330 : q332 = q333 + Real.log a) (q334 : q337 = q339) (q340 : q341 < q337) (q342 : q341 = q343) (q344 : q346 = Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q332) (q347 : q53 ≤ q40) (q348 : q53 = q45) (q349 : Real.log g ≤ q346)
     (q350 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q56) (q351 : HeckeWeil.Money.scale 4096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q352 : Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0) = HeckeWeil.Money.scale 200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q353 : Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 200
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)) (q354 : Real.log
     (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) = Real.log 1 + -Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     (q355 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q356 : Real.log 1 = 0) (q357 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q358 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q359 : q333 = HeckeWeil.Money.scale 40 q40) (q360 : q36 = HeckeWeil.Money.scale 52 q40) (q361 : q338 = -q328) (q362 : q329 = HeckeWeil.Money.scale 100 q40) => have q404 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q401 q403
     (HeckeWeil.Money.flipEq _ _ q362) :); have q413 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q408 (HeckeWeil.Money.payNeg _ _ _ _ q412) (@HeckeWeil.Money.weakenEq q338 _ q361) :); have q426 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q418 q425
     (HeckeWeil.Money.weakenEq _ _ q360) :); have q427 := (HeckeWeil.Money.stepLL _ _ _ q404 (HeckeWeil.Money.stepLL _ _ _ q413 q426) :); have q439 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q429 q438 (HeckeWeil.Money.weakenEq _ _ q359) :);
     have q453 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q447 q452 (@HeckeWeil.Money.flipEq _ _ q358) :); have q458 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q451 (HeckeWeil.Money.payRight _ _ _ q445 _ q457) (@HeckeWeil.Money.flipEq _ _ q357) :);
     have q463 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 2415449464315848119017587485406225655616503808 _) (HeckeWeil.Money.payLeft _ _ _ q462 _ q461) (HeckeWeil.Money.flipEq _ _ q356) :);
     have q464 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q439 q453) (HeckeWeil.Money.stepLL _ _ _ q458 q463) :); have q481 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q476 (HeckeWeil.Money.payLeft _ _ _ q468 _ q480)
     (@HeckeWeil.Money.flipEq _ _ q354) :); have q497 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 887296 q462 q468 _ _ q472) q496 (@HeckeWeil.Money.weakenEq _ _ q353) :); have q504 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q488 _ q495) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q502 q503) (@HeckeWeil.Money.weakenEq _ _ q352) :); have q513 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q489 _ q508) q512
     (HeckeWeil.Money.flipEq _ _ q348) :); have q514 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q481 q497) (HeckeWeil.Money.stepLL _ _ _ q504 q513) :); have q528 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q518
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q524 q527) (@HeckeWeil.Money.weakenEq q346 _ q344) :); have q539 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q533 q535) (HeckeWeil.Money.payLeft _ _ _ q532 _ q538)
     (HeckeWeil.Money.flipEq _ _ q342) :); have q551 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q543 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q547 q550) (HeckeWeil.Money.weakenEq _ _ q334) :);
     have q563 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q555 q562 (@HeckeWeil.Money.weakenEq q332 _ q330) :); have q564 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q528 q539) (HeckeWeil.Money.stepLL _ _ _ q551 q563) :);
     have q565 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q427 q464) (HeckeWeil.Money.stepLL _ _ _ q514 q564) :); have q573 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q569 (HeckeWeil.Money.payLeft _ _ _ q561 _ q572)
     (@HeckeWeil.Money.flipEq q328 _ q325) :); have q587 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q578 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q582 q586) (@HeckeWeil.Money.weakenEq q51 _ q324) :); have q605 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q594 q599) q604 (@HeckeWeil.Money.flipEq q55 _ q323) :); have q620 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q611 q619 (@HeckeWeil.Money.weakenEq q317 _ q318) :);
     have q621 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q573 q587) (HeckeWeil.Money.stepLL _ _ _ q605 q620) :); have q637 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q625 q636 (@HeckeWeil.Money.weakenEq q315 _ q316) :);
     have q653 := (HeckeWeil.Money.stepLT _ _ _ q637 (HeckeWeil.Money.payLt _ _ _ _ _ _ q644 q652 q355) :); have q664 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q659 (HeckeWeil.Money.payRight _ _ _ q663 _ q661) q349 :);
     have q665 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q654 q656 q350) q664 :); have q666 := (HeckeWeil.Money.stepLT _ _ _ q621 (HeckeWeil.Money.stepTL _ _ _ q653 q665) :);
     have q681 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q670 q674 q347) (HeckeWeil.Money.payLt _ _ _ _ _ _ q677 q680 q340) :); have q713 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q709
     (HeckeWeil.Money.payLeft _ _ _ q708 _ q712) q320 :); have q714 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q687 q691 q322) q713 :); have q726 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q708 _ q718) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q723 q725) q319 :); have q741 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q730 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q737 q740) q310 :); have q766 := (fun
     (q363 : q33 ≤ q304) => have q753 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q744 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q749 q752) q363 :); have q762 := (HeckeWeil.Money.stepLL _ _ _ q753 (HeckeWeil.Money.payLe _ _ _ _ _ _ q757 q761 q351) :);
     have q763 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTT _ _ _ q726 q741) q762 :); have q764 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q681 q714) q763 :); have q765 := (HeckeWeil.Money.stepLT _ _ _ q565
     (HeckeWeil.Money.stepTT _ _ _ q666 q764) :); (HeckeWeil.Money.crash _ q765 :) :); (HeckeWeil.Money.refuteLe _ _ q766 :)
   have q773 := fun (q768 : 0 < q336) (q769 : 0 ≤ q335) => have q772 := (fun (q770 : q313 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q769 q770) q768 :); (HeckeWeil.Money.refuteLe _ _ q772 :)
   have q774 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr g)
   have q775 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr q19) (HeckeWeil.Money.NormLemma.ticomm q24 s)
   have q776 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr q22) (HeckeWeil.Money.NormLemma.ticomm q24 s)
   have q777 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q775 q776
   have q778 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q774 q777
   have q779 := HeckeWeil.Money.NormLemma.tr _ _ _ q778 (@HeckeWeil.Money.NormLemma.tr _ _ q312 (@HeckeWeil.Money.NormLemma.tiass _ g q32) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q311 (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm g q32)))
   have q780 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q779 (HeckeWeil.Money.NormLemma.rr q14)
   have q781 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q35) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q782 := HeckeWeil.Money.NormLemma.tr _ _ _ q781 (HeckeWeil.Money.NormLemma.rpnat q35 99)
   have q783 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q35 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) q782
   have q784 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr a) q783
   have q785 := HeckeWeil.Money.NormLemma.tr _ _ _ q784 (HeckeWeil.Money.NormLemma.ticomm a q326)
   have q786 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q780 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q785)
   have q787 := HeckeWeil.Money.NormLemma.tr _ _ _ q786 (HeckeWeil.Money.NormLemma.ticomm q313 q335)
   have q788 := HeckeWeil.Money.Translate.rdiv (2 * g * (q19 + q27 + (q22 + q27)) + q14) (a * Param.P u)
   have q789 := HeckeWeil.Money.NormLemma.tr _ ((2 * g * (q19 + q27 + (q22 + q27)) + q14) * (a * Param.X u ^ 100)⁻¹ :) _ q788 q787
   have q790 := HeckeWeil.Money.Translate.rdiv s (OfScientific.ofScientific 1 false 200)
   have q791 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 200) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 199)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 199)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 200 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q792 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q791
   have q793 := HeckeWeil.Money.NormLemma.tr _ _ _ q792 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q794 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 200) q793
   have q795 := HeckeWeil.Money.NormLemma.qp_inv 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q796 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q794) q795
   have q797 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q796
   have q798 := HeckeWeil.Money.NormLemma.tr _ _ _ q797 (@HeckeWeil.Money.NormLemma.ticomm s _)
   have q799 := HeckeWeil.Money.Translate.r_le _ _ _ _ q789 (HeckeWeil.Money.NormLemma.tr _ _ _ q790 q798)
   have q802 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q35 50) (HeckeWeil.Money.relax _ _ ha)
   have q803 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q327) q802
   let q806 := q326 * (a * s)
   let q807 := HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 * q806
   let q809 := HeckeWeil.Money.scale 2 q807
   let q811 := HeckeWeil.Money.scale 2 q312
   let q812 := HeckeWeil.Money.scale 0 q313
   let q813 := HeckeWeil.Money.scale 2 q14
   have q814 := HeckeWeil.Money.payLeft _ _ _ q813 _ (HeckeWeil.Money.payLeaf 2 2 q312)
   have q815 := HeckeWeil.Money.payLeft _ _ _ (q812 + q809) _ q814
   have q816 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q312) _ (HeckeWeil.Money.payLeaf 2 2 q14)
   have q817 := HeckeWeil.Money.payLeft _ _ _ (q812 + q809) _ q816
   let q820 := HeckeWeil.Money.scale 4 q312 + q813
   have q821 := HeckeWeil.Money.payScale 1 2 (q820 + (q812 + q809)) (q820 + (q812 + HeckeWeil.Money.scale 4 q807)) q807 (@HeckeWeil.Money.payRight 2 _ _ _ q807 (@HeckeWeil.Money.payRight 2 q809 _ q812 q807
     (@HeckeWeil.Money.payLeaf 2 2 q807)))
   have q826 := fun (q804 : q313 = q313) (q805 : q14 ≤ q807) (q808 : q809 < q313) => have q818 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q313 (@HeckeWeil.Money.payLeft 2 _ _ q809 q313
     (@HeckeWeil.Money.payLeaf 0 2 q313))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q815 q817) (HeckeWeil.Money.weakenEq _ _ q804) :); have q819 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q817 (@HeckeWeil.Money.payRight 2 _ _ _ q807
     (@HeckeWeil.Money.payRight 2 q809 _ q812 q807 (@HeckeWeil.Money.payLeaf 2 2 q807))) q805 :); have q822 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q821 (@HeckeWeil.Money.payRight 1 _ _ q820 q313 (@HeckeWeil.Money.payLeft 1 q812 _ q809 q313
     (@HeckeWeil.Money.payLeaf 0 1 q313))) q808 :); have q825 := (fun (q810 : q811 ≤ q313) => have q823 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q312 (@HeckeWeil.Money.payLeft 2 _ q820 _ q312 q814))
     (@HeckeWeil.Money.payRight 1 _ _ _ q313 (@HeckeWeil.Money.payLeft 1 _ _ q809 q313 (@HeckeWeil.Money.payLeaf 1 1 q313))) q810 :); have q824 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q818 q819)
     (HeckeWeil.Money.stepTL _ _ _ q822 q823) :); (HeckeWeil.Money.crash _ q824 :) :); (HeckeWeil.Money.refuteLe _ _ q825 :)
   have q827 := HeckeWeil.Money.Translate.rdiv (s * Param.P u) (OfScientific.ofScientific 1 false 300)
   have q828 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q783
   have q829 := HeckeWeil.Money.NormLemma.tr _ _ _ q828 (HeckeWeil.Money.NormLemma.ticomm s q326)
   have q830 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 300) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 299)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 299)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 300 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q831 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q830
   have q832 := HeckeWeil.Money.NormLemma.tr _ _ _ q831 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q833 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 300) q832
   have q834 := HeckeWeil.Money.NormLemma.qp_inv 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q835 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q833) q834
   have q836 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q829 q835
   have q837 := HeckeWeil.Money.NormLemma.tr _ _ _ q836 (@HeckeWeil.Money.NormLemma.ticomm _ _)
   have q838 := HeckeWeil.Money.NormLemma.tr _ (s * Param.X u ^ 100 * (OfScientific.ofScientific 1 false 300)⁻¹ :) _ q827 q837
   have q839 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr a) q838
   have q840 := HeckeWeil.Money.NormLemma.rr
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q841 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q326) (HeckeWeil.Money.NormLemma.ticomm s a)
   have q842 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.tiass q326 s a) q841
   have q843 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q840 q842
   have q844 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ a) q843
   have q845 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm a _) q844
   have q846 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q14) (HeckeWeil.Money.NormLemma.tr _ _ _ q839 q845)
   have q847 := HeckeWeil.Money.Translate.yes _ _ q846 (@And.right _ _ hd)
   let q849 := Real.log q807
   let q850 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q849
   have q855 := fun (q848 : q850 < q314) (q851 : 0 < q313) => have q854 := (fun (q852 : q313 ≤ q809) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q313 q314 (HeckeWeil.Money.Bridge.right q313) _ q809 q850
     (@HeckeWeil.Money.Bridge.dyadic _ q807 q849 (@HeckeWeil.Money.Bridge.right q807) 1) q851 q852) q848 :); (HeckeWeil.Money.refuteLe _ _ q854 :)
   let q859 := Real.log q806
   let q861 := Real.log (a * s)
   let q876 := HeckeWeil.Money.scale 1024 q328
   let q877 := HeckeWeil.Money.scale 1024 q329 + q876
   let q878 := HeckeWeil.Money.scale 1024 q337
   have q879 := HeckeWeil.Money.payLeft _ _ _ q878 _ (HeckeWeil.Money.payLeaf 0 1024 q338)
   have q880 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024 (Real.log a)) _ q879
   let q881 := HeckeWeil.Money.scale 1024 q341
   let q882 := HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 1024
     (Real.log s)
   let q883 := q881 + q882
   let q884 := HeckeWeil.Money.scale 544950 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 341174 (Real.log 1) + q883
   have q885 := HeckeWeil.Money.payRight _ _ _ q884 _ (HeckeWeil.Money.payRight _ _ _ q877 _ q880)
   let q886 := HeckeWeil.Money.scale 1024 q314
   let q887 := q886 + HeckeWeil.Money.scale 1024 q861
   let q888 := HeckeWeil.Money.scale 1024 q859
   let q889 := HeckeWeil.Money.scale 1024 q849
   let q890 := q887 + (q888 + (q889 + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))))
   let q891 := q890 + (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 307200
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))))
   have q892 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024 q329) _ (HeckeWeil.Money.payLeaf 0 1024 q328)
   let q893 := q409 + q878
   have q894 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1024 (Real.log a) + q893) _ q892
   have q895 := HeckeWeil.Money.payLeft _ _ _ q891 _ (HeckeWeil.Money.payRight _ _ _ q884 _ q894)
   let q897 := HeckeWeil.Money.scale 1024 q329 + q415
   let q898 := q897 + (HeckeWeil.Money.scale 1024 (Real.log a) + q893)
   have q899 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 544950 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 340150 1024 (Real.log 1))
   have q900 := HeckeWeil.Money.payLeft _ _ _ q898 _ (HeckeWeil.Money.payLeft _ _ _ q883 _ q899)
   let q901 := q890 + (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 2048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 307200
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))))
   have q902 := HeckeWeil.Money.payLeaf 1024 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q903 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q902
   have q904 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q903
   have q905 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 307200 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))) _ q904
   have q906 := HeckeWeil.Money.payRight _ _ _ (q884 + q898) _ (HeckeWeil.Money.payRight _ _ _ q890 _ q905)
   have q907 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q901 _ q900) (HeckeWeil.Money.payNeg _ _ _ _ q906)
   have q908 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 544950 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340150 (Real.log 1)) _ (@HeckeWeil.Money.payRight 1024 q882 _ q881 _
     (@HeckeWeil.Money.payLeft 1024 _ _ _ _ (@HeckeWeil.Money.payLeaf 1024 1024 _)))
   have q909 := HeckeWeil.Money.payLeft _ _ _ q901 _ (HeckeWeil.Money.payLeft _ _ _ q898 _ q908)
   have q911 := HeckeWeil.Money.payLeaf 0 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))
   have q912 := HeckeWeil.Money.payRight _ _ _ q888 _ (HeckeWeil.Money.payRight _ _ _ q889 _ q911)
   have q913 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 2048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 307200
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))) _ (HeckeWeil.Money.payRight _ _ _ q887 _ q912)
   let q914 := q881 + (HeckeWeil.Money.scale 2048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 1024
     (Real.log s))
   let q915 := HeckeWeil.Money.scale 544950 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340150 (Real.log 1) + q914 + q898
   have q916 := HeckeWeil.Money.payLeaf 0 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q917 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q916
   have q918 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q917
   have q919 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 307200 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))) _ q918
   let q920 := q889 + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))
   let q921 := q888 + q920
   let q922 := q887 + q921
   let q923 := HeckeWeil.Money.scale 544950 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 341174 (Real.log 1) + q914 + q898
   have q924 := HeckeWeil.Money.payRight _ _ _ q923 _ (HeckeWeil.Money.payRight _ _ _ q922 _ q919)
   have q925 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1024 q915 _ _ _ (@HeckeWeil.Money.payLeft 1024 _ _ q898 _ (@HeckeWeil.Money.payLeft 1024 _ _ q914 _ q899))) (HeckeWeil.Money.payNeg _ _ _ _ q924)
   have q927 := HeckeWeil.Money.payLeaf 0 307200 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q928 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))) _ q927
   have q929 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 2048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q928
   have q930 := HeckeWeil.Money.payRight _ _ _ q923 _ (HeckeWeil.Money.payRight _ _ _ q922 _ q929)
   have q931 := HeckeWeil.Money.payScale 1024 300 (q923 + (q922 + (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 2048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))))) (q923 + (q922 + (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 2048
     (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 307200
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q930
   have q932 := HeckeWeil.Money.payLeaf 0 1024 (Real.log (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0))
   have q933 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1024 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))) _ q932
   have q934 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 307200 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q933
   have q935 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 2048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q934
   have q936 := HeckeWeil.Money.payRight _ _ _ q923 _ (HeckeWeil.Money.payRight _ _ _ q922 _ q935)
   have q939 := HeckeWeil.Money.payLeaf 237750 307200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q940 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 340150 (Real.log 1)) _ q939
   have q941 := HeckeWeil.Money.payLeft _ _ _ q898 _ (HeckeWeil.Money.payLeft _ _ _ q914 _ q940)
   let q942 := q922 + (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 2048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))))
   let q943 := HeckeWeil.Money.scale 237750 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340150 (Real.log 1) + q914 + q898
   have q944 := HeckeWeil.Money.payScale 1024 300 (q943 + q942) (q915 + q942) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q942 _ q941)
   have q945 := HeckeWeil.Money.payLeft _ _ _ q942 _ (@HeckeWeil.Money.payLeft 1024 _ _ q898 _ (@HeckeWeil.Money.payLeft 1024 _ _ q914 _ q899))
   have q946 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q933
   have q947 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 2048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q946
   have q948 := HeckeWeil.Money.payRight _ _ _ q943 _ (HeckeWeil.Money.payRight _ _ _ q922 _ q947)
   have q950 := HeckeWeil.Money.payLeaf 0 204800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q951 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1024 (Real.log (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))) _ q950
   have q952 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q951
   have q953 := HeckeWeil.Money.payRight _ _ _ q943 _ (HeckeWeil.Money.payRight _ _ _ q922 _ q952)
   let q954 := q922 + (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 204800
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))))
   let q955 := q943 + q954
   have q956 := HeckeWeil.Money.payScale 1024 200 (q943 + (q922 + (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))))) q955 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q953
   have q957 := HeckeWeil.Money.payLeaf 1024 1024 (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))
   have q958 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1024 (Real.log (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0))) _ q957
   have q959 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q958
   have q960 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q959
   have q961 := HeckeWeil.Money.payRight _ _ _ q943 _ (HeckeWeil.Money.payRight _ _ _ q922 _ q960)
   have q963 := HeckeWeil.Money.payLeaf 237750 204800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q964 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 340150 (Real.log 1)) _ q963
   have q965 := HeckeWeil.Money.payLeft _ _ _ q898 _ (HeckeWeil.Money.payLeft _ _ _ q914 _ q964)
   have q966 := HeckeWeil.Money.payScale 1024 200 q955 (HeckeWeil.Money.scale 442550 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 340150 (Real.log 1) + q914 + q898 + q954) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q954 _ q965)
   have q967 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 442550 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 340150 1024 (Real.log 1))
   have q968 := HeckeWeil.Money.payLeft _ _ _ q898 _ (HeckeWeil.Money.payLeft _ _ _ q914 _ q967)
   have q969 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q966 (HeckeWeil.Money.payLeft _ _ _ q954 _ q968)
   have q971 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 204800
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))) _ (@HeckeWeil.Money.payLeft 1024 _ q887 q921 q861 (@HeckeWeil.Money.payRight 1024 _ _ q886 q861 (@HeckeWeil.Money.payLeaf 0 1024 q861)))
   let q972 := HeckeWeil.Money.scale 442550 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 341174 (Real.log 1) + q914
   have q973 := HeckeWeil.Money.payRight _ _ _ (q972 + q898) _ q971
   have q974 := HeckeWeil.Money.payLeft _ _ _ q893 _ (HeckeWeil.Money.payLeaf 1024 1024 (Real.log a))
   have q975 := HeckeWeil.Money.payRight _ _ _ q972 _ (HeckeWeil.Money.payRight _ _ _ q897 _ q974)
   let q976 := q886 + HeckeWeil.Money.scale 0 q861 + q921 + (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 204800
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))))
   have q977 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) _
     (HeckeWeil.Money.payLeaf 1024 1024 (Real.log s))
   have q978 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 442550 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 341174 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q881 _ q977)
   let q979 := q897 + (HeckeWeil.Money.scale 2048 (Real.log a) + q893)
   have q980 := HeckeWeil.Money.payLeft _ _ _ q976 _ (HeckeWeil.Money.payLeft _ _ _ q979 _ q978)
   have q981 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q976 _ q975) q980
   have q983 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 442550 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 341174 (Real.log 1)) _ (@HeckeWeil.Money.payRight 1024 q882 _ q881 _
     (@HeckeWeil.Money.payLeft 1024 _ _ _ _ (@HeckeWeil.Money.payLeaf 1024 1024 _)))
   have q984 := HeckeWeil.Money.payLeft _ _ _ q976 _ (HeckeWeil.Money.payLeft _ _ _ q979 _ q983)
   have q985 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 442550 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 341174 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 1024 q881 _ q882 q341
     (@HeckeWeil.Money.payLeaf 1024 1024 q341))
   have q986 := HeckeWeil.Money.payLeft _ _ _ q976 _ (HeckeWeil.Money.payLeft _ _ _ q979 _ q985)
   have q990 := HeckeWeil.Money.payRight _ _ _ q409 _ (HeckeWeil.Money.payLeaf 0 1024 q337)
   have q991 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048 (Real.log a)) _ q990
   let q992 := HeckeWeil.Money.scale 2048 q341 + q882
   let q993 := HeckeWeil.Money.scale 442550 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 341174 (Real.log 1) + q992
   have q994 := HeckeWeil.Money.payRight _ _ _ q993 _ (HeckeWeil.Money.payRight _ _ _ q897 _ q991)
   have q995 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2048 (Real.log a)) _ (@HeckeWeil.Money.payLeft 1024 q409 _ q545 q338 (HeckeWeil.Money.payLeaf 0 1024 q338))
   have q996 := HeckeWeil.Money.payRight _ _ _ q993 _ (HeckeWeil.Money.payRight _ _ _ q897 _ q995)
   have q997 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q861) _ (HeckeWeil.Money.payLeaf 1024 1024 q314)
   have q998 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 204800
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q921 _ q997)
   let q999 := HeckeWeil.Money.scale 1024 q338
   let q1000 := q999 + q545
   have q1001 := HeckeWeil.Money.payRight _ _ _ (q993 + (q897 + (HeckeWeil.Money.scale 2048 (Real.log a) + q1000))) _ q998
   have q1002 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q976 _ q996) q1001
   have q1004 := HeckeWeil.Money.payLeft _ _ _ q415 _ (HeckeWeil.Money.payLeaf 0 1024 q329)
   let q1005 := HeckeWeil.Money.scale 1024 (Real.log a) + q1000
   have q1006 := HeckeWeil.Money.payRight _ _ _ q993 _ (HeckeWeil.Money.payLeft _ _ _ q1005 _ q1004)
   let q1007 := HeckeWeil.Money.scale 2048 q314
   let q1008 := q1007 + HeckeWeil.Money.scale 0 q861
   let q1009 := q1008 + q921 + (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 204800
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))))
   have q1010 := HeckeWeil.Money.payLeft _ _ _ q1009 _ (@HeckeWeil.Money.payRight 1024 _ _ q993 _ (@HeckeWeil.Money.payRight 1024 q1005 _ q897 _ (@HeckeWeil.Money.payLeft 1024 _ _ q1000 _ (HeckeWeil.Money.payLeaf 1024 1024 (Real.log a)))))
   have q1011 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1009 _ q1006) q1010
   have q1012 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q329) _ (HeckeWeil.Money.payLeaf 0 1024 q328)
   have q1013 := HeckeWeil.Money.payRight _ _ _ q993 _ (HeckeWeil.Money.payLeft _ _ _ q1005 _ q1012)
   have q1015 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 204800
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))) _ (@HeckeWeil.Money.payRight 1024 _ q921 q1008 q859 (@HeckeWeil.Money.payLeft 1024 _ q888 q920 q859
     (@HeckeWeil.Money.payLeaf 0 1024 q859)))
   have q1016 := HeckeWeil.Money.payRight _ _ _ (q993 + (HeckeWeil.Money.scale 0 q329 + q876 + q1005)) _ q1015
   have q1017 := HeckeWeil.Money.payLeft _ _ _ (q1008 + (HeckeWeil.Money.scale 0 q859 + q920) + (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 204800
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))))) _ (@HeckeWeil.Money.payRight 1024 _ _ q993 q329 (@HeckeWeil.Money.payLeft 1024 _ q877 q1005 q329
     (@HeckeWeil.Money.payLeft 1024 _ _ q876 q329 (HeckeWeil.Money.payLeaf 0 1024 q329))))
   have q1018 := HeckeWeil.Money.payRight _ _ _ q1007 _ (HeckeWeil.Money.payLeaf 0 1024 q861)
   have q1019 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q859 + q920) _ q1018
   have q1020 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 204800
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))) _ q1019
   let q1021 := q877 + q1005
   let q1022 := q993 + q1021
   have q1023 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1017 (HeckeWeil.Money.payRight _ _ _ q1022 _ q1020)
   let q1025 := q1007 + HeckeWeil.Money.scale 1024 q861
   have q1026 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) _
     (HeckeWeil.Money.payLeaf 0 1024 q849)
   have q1027 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q859) _ q1026
   have q1028 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 204800
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))) _ (HeckeWeil.Money.payRight _ _ _ q1025 _ q1027)
   have q1029 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q849) _ q911
   have q1030 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q859) _ q1029
   have q1031 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 204800
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))) _ (HeckeWeil.Money.payRight _ _ _ q1025 _ q1030)
   have q1032 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q849 + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) _
     (HeckeWeil.Money.payLeaf 0 1024 q859)
   have q1033 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 204800
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))) _ (HeckeWeil.Money.payRight _ _ _ q1025 _ q1032)
   have q1034 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1022 _ q1031) (HeckeWeil.Money.payRight _ _ _ q1022 _ q1033)
   have q1037 := HeckeWeil.Money.payLeaf 204800 237750 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1038 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 341174 (Real.log 1)) _ q1037
   have q1039 := HeckeWeil.Money.payLeft _ _ _ q1021 _ (HeckeWeil.Money.payLeft _ _ _ q992 _ q1038)
   let q1040 := q888 + (HeckeWeil.Money.scale 0 q849 + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)))
   let q1041 := q1025 + q1040
   let q1042 := q1041 + (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 204800
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))))
   let q1043 := HeckeWeil.Money.scale 204800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 341174 (Real.log 1) + q992 + q1021
   let q1044 := q1043 + q1042
   have q1045 := HeckeWeil.Money.payScale 25 9510 q1044 (q1022 + q1042) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1042 _ q1039)
   have q1046 := HeckeWeil.Money.payLeaf 204800 102400 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q1047 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1024 (Real.log (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))) _ q1046
   have q1048 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1047
   have q1049 := HeckeWeil.Money.payRight _ _ _ q1043 _ (HeckeWeil.Money.payRight _ _ _ q1041 _ q1048)
   let q1050 := q1041 + (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 307200
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))))
   have q1051 := HeckeWeil.Money.payScale 25 4096 q1044 (q1043 + q1050) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q1049
   have q1053 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 341174 (Real.log 1)) _ (@HeckeWeil.Money.payLeft 1024 q881 _ q882 q341
     (@HeckeWeil.Money.payLeaf 1024 1024 q341))
   have q1054 := HeckeWeil.Money.payLeft _ _ _ q1050 _ (HeckeWeil.Money.payLeft _ _ _ q1021 _ q1053)
   let q1055 := HeckeWeil.Money.scale 204800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 341174 (Real.log 1) + q883
   have q1056 := HeckeWeil.Money.payRight _ _ _ q1055 _ (@HeckeWeil.Money.payRight 1024 q1005 _ q877 q337 (@HeckeWeil.Money.payRight 1024 q1000 _ _ q337 (@HeckeWeil.Money.payRight 1024 q545 q878 q999 q337
     (HeckeWeil.Money.payLeaf 0 1024 q337))))
   have q1058 := HeckeWeil.Money.payLeaf 0 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q1059 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q1058
   have q1060 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 307200 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))) _ q1059
   let q1061 := q877 + (HeckeWeil.Money.scale 1024 (Real.log a) + (q999 + q878))
   let q1062 := q1055 + q1061
   have q1063 := HeckeWeil.Money.payRight _ _ _ q1062 _ (HeckeWeil.Money.payRight _ _ _ q1041 _ q1060)
   have q1064 := HeckeWeil.Money.payLeaf 341174 339126 (Real.log 1)
   have q1065 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1064
   have q1066 := HeckeWeil.Money.payLeft _ _ _ q1061 _ (HeckeWeil.Money.payLeft _ _ _ q883 _ q1065)
   let q1067 := q1041 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 307200
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))))
   have q1069 := HeckeWeil.Money.payLeaf 204800 339126 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1070 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 341174 (Real.log 1)) _ q1069
   have q1071 := HeckeWeil.Money.payLeft _ _ _ q1061 _ (HeckeWeil.Money.payLeft _ _ _ q883 _ q1070)
   let q1072 := HeckeWeil.Money.scale 543926 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 341174 (Real.log 1) + q883 + q1061
   have q1073 := HeckeWeil.Money.payScale 339126 1 (q1062 + q1067) (q1072 + q1067) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1067 _ q1071)
   have q1074 := HeckeWeil.Money.payRight _ _ _ q1072 _ (HeckeWeil.Money.payRight _ _ _ q1041 _ q1060)
   have q1076 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1024 q861) _ (HeckeWeil.Money.payLeaf 1024 1024 q314)
   have q1077 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 307200
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q1040 _ q1076)
   have q1078 := HeckeWeil.Money.payLeaf 543926 1024 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1079 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 341174 (Real.log 1)) _ q1078
   have q1080 := HeckeWeil.Money.payLeft _ _ _ q1061 _ (HeckeWeil.Money.payLeft _ _ _ q883 _ q1079)
   let q1081 := q887 + q1040 + (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 307200
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)))))
   let q1082 := q884 + q1061
   have q1083 := HeckeWeil.Money.payScale 1024 1 (q1072 + q1081) (q1082 + q1081) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1081 _ q1080)
   have q1084 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 339126 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + HeckeWeil.Money.scale 1024
     (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 307200
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + (HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) + HeckeWeil.Money.scale 1024 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0))))) _ (@HeckeWeil.Money.payRight 1024 q1040 _ q887 q849 (@HeckeWeil.Money.payRight 1024 _ _ q888 q849
     (@HeckeWeil.Money.payLeft 1024 _ q889 _ q849 (HeckeWeil.Money.payLeaf 0 1024 q849))))
   have q1085 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1083 (HeckeWeil.Money.payRight _ _ _ q1082 _ q1084)
   have q1091 := fun (q856 : Real.log 1 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q857 : Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q858 : q849 = Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) + q859)
     (q860 : q859 = q329 + q861) (q862 : q328 = q329 + Real.log a) (q863 : q337 = q339) (q864 : q341 < q337) (q865 : q341 = q343) (q866 : q861 = Real.log a + Real.log s) (q867 : HeckeWeil.Money.scale 9510 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q868 : Real.log
     (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0) = HeckeWeil.Money.scale 200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q869 : Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 200
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1606938044258990275541962092341162602522202993782792835301375 0)) (q870 : Real.log
     (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0) = HeckeWeil.Money.scale 300 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q871 : Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 300
     (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 0)) (q872 : Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) = Real.log 1 + -Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     (q873 : Real.log (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) = Real.log 1 + -Real.log
     (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     (q874 : q338 = -q328) => have q896 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q891 _ q885) (HeckeWeil.Money.payNeg _ _ _ _ q895) (@HeckeWeil.Money.weakenEq q338 _ q874) :);
     have q910 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q907 q909 (@HeckeWeil.Money.flipEq _ _ q873) :); have q926 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q915 _ q913) q925 (@HeckeWeil.Money.weakenEq _ _ q872) :);
     have q937 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q931 q936) (@HeckeWeil.Money.payRight 1024 _ _ q923 _ (@HeckeWeil.Money.payRight 1024 _ _ q922 _ (@HeckeWeil.Money.payLeft 1024 _ _ _ _ q918)))
     (@HeckeWeil.Money.flipEq _ _ q871) :); have q938 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q896 q910) (HeckeWeil.Money.stepLL _ _ _ q926 q937) :); have q949 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q944 q945) q948 (@HeckeWeil.Money.flipEq _ _ q870) :); have q962 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1024 _ _ q943 _ (@HeckeWeil.Money.payRight 1024 _ _ q922 _
     (@HeckeWeil.Money.payLeft 1024 _ _ _ _ q904))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q956 q961) (@HeckeWeil.Money.weakenEq _ _ q869) :); have q970 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q961 q969 (@HeckeWeil.Money.weakenEq _ _ q868) :);
     have q982 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q973 q981 (HeckeWeil.Money.weakenEq _ _ q866) :); have q987 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q984 q980) q986
     (HeckeWeil.Money.flipEq _ _ q865) :); have q988 := (HeckeWeil.Money.stepLL _ _ _ q970 (HeckeWeil.Money.stepLL _ _ _ q982 q987) :); have q989 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q949 q962) q988 :);
     have q1003 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q976 _ q994) q1002 (HeckeWeil.Money.weakenEq _ _ q863) :); have q1014 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1011
     (HeckeWeil.Money.payLeft _ _ _ q1009 _ q1013) (@HeckeWeil.Money.flipEq q328 _ q862) :); have q1024 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1016 q1023 (@HeckeWeil.Money.weakenEq q859 _ q860) :);
     have q1035 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1022 _ q1028) q1034 (@HeckeWeil.Money.weakenEq q849 _ q858) :); have q1036 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1003 q1014)
     (HeckeWeil.Money.stepLL _ _ _ q1024 q1035) :); have q1052 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1045 q1051 q867 :); have q1057 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1054 (HeckeWeil.Money.payLeft _ _ _ q1050 _ q1056) q864 :);
     have q1068 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1063 (HeckeWeil.Money.payLeft _ _ _ q1067 _ q1066) q857 :); have q1075 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1067 _ q1066)
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1073 q1074) q856 :); have q1090 := (fun (q875 : q314 ≤ q850) => have q1086 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1072 _ q1077) q1085 q875 :);
     have q1087 := (HeckeWeil.Money.stepTT _ _ _ q1068 (HeckeWeil.Money.stepTL _ _ _ q1075 q1086) :); have q1088 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1052 q1057) q1087 :);
     have q1089 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q938 q989) (HeckeWeil.Money.stepLT _ _ _ q1036 q1088) :); (HeckeWeil.Money.crash _ q1089 :) :); (HeckeWeil.Money.refuteLe _ _ q1090 :)
   have q1092 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1098 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
   have q1102 := fun (q1093 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1094 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q1096 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q1093 :);
     have q1097 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _
     (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q1094 :); have q1101 := (fun (q1095 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
     have q1099 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q1098 q1095 :);
     have q1100 := (HeckeWeil.Money.stepTT _ _ _ q1096 (HeckeWeil.Money.stepTL _ _ _ q1097 q1099) :); (HeckeWeil.Money.crash _ q1100 :) :); (HeckeWeil.Money.refuteLe _ _ q1101 :)
   have q1103 := HeckeWeil.Money.protectCut _ q1102 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q1104 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q1092 1) HeckeWeil.Money.DB.onePos q1103
   have q1113 := fun (q1105 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1106 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q1108 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
     (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q1105 :);
     have q1109 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
     (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q1106 :); have q1112 := (fun (q1107 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q1110 := (HeckeWeil.Money.stepTL _ _ _ q1109
     (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q1107) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q1108 q1110) :) :); (HeckeWeil.Money.refuteLe _ _ q1112 :)
   have q1114 := HeckeWeil.Money.protectCut _ q1113 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q1115 := HeckeWeil.Money.Bridge.cmpLt _ _ _ q1092 _ _ _ (HeckeWeil.Money.Bridge.right 1) q215 q1114
   have q1116 := HeckeWeil.Money.DB.scaleSame 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 q806
   have q1117 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 100 q188) (HeckeWeil.Money.DB.mulPP _ _ ha hs)
   have q1118 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.Same.pos q1116 q1117)
   have q1119 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 100 q188) ha
   have q1120 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ ha hs)
   have q1121 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
   have q1122 := HeckeWeil.Money.LogConst.splitLog 1606938044258990275541962092341162602522202993782792835301375 1 200 0 rfl
   have q1123 := HeckeWeil.Money.LogConst.splitLog 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 4 200 1606938044258990275541962092341162602522202993782792835301375 rfl
   have q1124 := HeckeWeil.Money.LogConst.splitLog 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 1 300 0 rfl
   have q1125 := HeckeWeil.Money.LogConst.splitLog 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 4 300 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375 rfl
   have q1126 := HeckeWeil.Money.LogConst.ratLog 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999
   have q1127 := HeckeWeil.Money.LogConst.ratLog 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999
   let q1135 := HeckeWeil.Money.scale 1 q806
   let q1140 := HeckeWeil.Money.scale 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q807
   let q1141 := q1135 + q1140
   let q1142 := HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q313 + q1141
   let q1143 := HeckeWeil.Money.scale 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q311
   have q1144 := HeckeWeil.Money.payLeaf 0 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q312
   let q1145 := HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q14
   have q1146 := HeckeWeil.Money.payRight _ _ _ q1143 _ (HeckeWeil.Money.payLeft _ _ _ q1145 _ q1144)
   let q1147 := HeckeWeil.Money.scale 0 q312 + q1145
   let q1148 := q1143 + q1147 + q1142
   let q1149 := HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q312
   let q1150 := q1149 + q1145
   have q1151 := HeckeWeil.Money.payScale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 q1148
     (q1143 + q1150 + q1142) q312 (HeckeWeil.Money.payLeft _ _ _ q1142 _ q1146)
   let q1152 := HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q311
   have q1153 := HeckeWeil.Money.payScale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 2 q1148
     (q1152 + q1147 + q1142) q311 (@HeckeWeil.Money.payLeft 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q1142 q311
     (@HeckeWeil.Money.payLeft 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1143 _ q1147 q311
     (@HeckeWeil.Money.payLeaf 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q311)))
   let q1155 := q812 + q1141
   have q1156 := HeckeWeil.Money.payLeft _ _ _ q1155 _
     (@HeckeWeil.Money.payRight 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1150 _ q1152 q14
     (@HeckeWeil.Money.payRight 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1145 _ q1149 q14
     (@HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q14)))
   have q1157 := HeckeWeil.Money.payPlus _ _ _ _ _ _
     (@HeckeWeil.Money.payLeft 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ _ q312
     (@HeckeWeil.Money.payRight 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1147 q1150 q1152 q312
     (HeckeWeil.Money.payLeft _ _ _ q1145 _ q1144))) q1156
   let q1159 := q1152 + (q1149 + HeckeWeil.Money.scale 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q14)
   have q1160 := HeckeWeil.Money.payRight _ _ _ q1159 _ (@HeckeWeil.Money.payRight 1 _ q1141 q812 q806 (@HeckeWeil.Money.payLeft 1 _ q1135 q1140 q806 (@HeckeWeil.Money.payLeaf 0 1 q806)))
   let q1161 := HeckeWeil.Money.scale 0 q806
   let q1162 := q1159 + (q812 + (q1161 + q1140))
   have q1163 := HeckeWeil.Money.payScale 1 1 q1162 (q1159 + q1155) q806 q1160
   have q1164 := HeckeWeil.Money.payRight _ _ _ q1159 _
     (@HeckeWeil.Money.payRight 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q812 q807
     (@HeckeWeil.Money.payRight 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1140 _ q1161 q807
     (@HeckeWeil.Money.payLeaf 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q807)))
   let q1165 := q812 + (q1161 + HeckeWeil.Money.scale 3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q807)
   have q1166 := HeckeWeil.Money.payScale 1 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1162
     (q1159 + q1165) q807 q1164
   have q1169 := HeckeWeil.Money.payLeft _ _ _ q1165 _
     (@HeckeWeil.Money.payRight 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1150 _ q1152 q14
     (@HeckeWeil.Money.payRight 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1145 _ q1149 q14
     (@HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q14)))
   let q1170 := q1152 + q1150
   have q1171 := HeckeWeil.Money.payRight _ _ _ q1170 _
     (@HeckeWeil.Money.payRight 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q812 q807
     (@HeckeWeil.Money.payRight 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q1161 q807
     (@HeckeWeil.Money.payLeaf 3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q807)))
   have q1173 := HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q807) _
     (HeckeWeil.Money.payLeaf 0 1 q806)
   have q1174 := HeckeWeil.Money.payRight _ _ _ q1170 _ (HeckeWeil.Money.payRight _ _ _ q812 _ q1173)
   have q1176 := HeckeWeil.Money.payRight _ _ _ q1170 _
     (@HeckeWeil.Money.payRight 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1141 _ q812 q807
     (@HeckeWeil.Money.payRight 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1140 _ q1135 q807
     (@HeckeWeil.Money.payLeaf 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q807)))
   have q1177 := HeckeWeil.Money.payScale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 2
     (q1170 + q1155) (q1170 + (q812 + (q1135 + HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q807))) q807 q1176
   have q1178 := HeckeWeil.Money.payRight _ _ _ q1170 _
     (@HeckeWeil.Money.payLeft 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q812 _ q1141 q313
     (@HeckeWeil.Money.payLeaf 0 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q313))
   have q1184 := fun (q1132 : HeckeWeil.Money.scale 1 q312 = HeckeWeil.Money.scale 2 q311) (q1133 : q313 = q313)
     (q1134 : HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q807 = q1135)
     (q1136 : q14 ≤ q807) (q1137 : 0 < q806) (q1138 : q809 < q313) => have q1154 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1151 q1153 (@HeckeWeil.Money.weakenEq _ _ q1132) :); have q1158 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q1142 _ q313
     (@HeckeWeil.Money.payLeft 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q812 _ q1141 q313
     (@HeckeWeil.Money.payLeaf 0 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q313))) q1157
     (HeckeWeil.Money.weakenEq _ _ q1133) :); have q1167 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1163 q1166 (@HeckeWeil.Money.flipEq _ q1135 q1134) :); have q1168 := (HeckeWeil.Money.stepLL _ _ _ q1154
     (HeckeWeil.Money.stepLL _ _ _ q1158 q1167) :); have q1172 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1169 q1171 q1136 :); have q1175 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) q1174 q1137 :);
     have q1179 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1177 q1178 q1138 :); have q1183 := (fun (q1139 : q311 ≤ 0) => have q1180 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payLeft 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q1170 q1142 q311
     (@HeckeWeil.Money.payLeft 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1143 q1152 q1150 q311
     (@HeckeWeil.Money.payLeaf 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q311)))
     (@HeckeWeil.Money.payZero 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _) q1139 :);
     have q1181 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1172 q1175) (HeckeWeil.Money.stepTL _ _ _ q1179 q1180) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1168 q1181) :) :);
     (HeckeWeil.Money.refuteLe _ _ q1183 :)
   have q1185 := HeckeWeil.Money.DB.mulScale 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 q806
   have q1192 := fun (q1188 : 0 < q345) => have q1191 := (fun (q1189 : q331 ≤ 0) => have q1190 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q331) q1189 :); (HeckeWeil.Money.absurdLe _ _ q1190 q1188 :) :);
     (HeckeWeil.Money.refuteLe _ _ q1191 :)
   have q1193 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q35) (HeckeWeil.Money.NormLemma.qp_nat 39)
   have q1194 := HeckeWeil.Money.NormLemma.tr _ _ _ q1193 (HeckeWeil.Money.NormLemma.rpnat q35 39)
   have q1195 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q35 (Nat.cast (OfNat.ofNat (nat_lit 40)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 40) q1194
   have q1196 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q1195
   have q1197 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr a) q1196
   have q1198 := HeckeWeil.Money.NormLemma.tr _ _ _ q1197 (@HeckeWeil.Money.NormLemma.tr _ _ q345 (@HeckeWeil.Money.NormLemma.ticomm a _) (@HeckeWeil.Money.NormLemma.tiass _ _ a))
   have q1199 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr g) q1198
   have q1200 := HeckeWeil.Money.stepTL _ _ _ hg (HeckeWeil.Money.Translate.yes _ _ q1199 hga)
   have q1201 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q1192 q1200)
   have q1202 := HeckeWeil.Money.DB.logPosLe _ _ q182 (HeckeWeil.Money.flipEq _ _ q187)
   have q1203 := HeckeWeil.Money.DB.logPosLe _ _ hg (HeckeWeil.Money.Translate.yes _ _ q1199 hga)
   have q1204 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
   have q1205 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q1212 := fun (q1207 : 0 < q311) (q1208 : 0 ≤ g) => have q1211 := (fun (q1209 : q32 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q1209 q1208) q1207 :); (HeckeWeil.Money.refuteLe _ _ q1211 :)
   let q1217 := HeckeWeil.Money.scale 14196736 (Real.log q24) + q37
   let q1218 := q39 + (q63 + q233) + q1217
   have q1219 := HeckeWeil.Money.payLeaf 163262464 1811935547380613130249777109652679372360908800000000000000000000000000000000000000000000000000000000181193554738061313024977710965267937236090880000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1220 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q166 _ q1219)
   have q1221 := HeckeWeil.Money.payLeft _ _ _ q232 _ (HeckeWeil.Money.payLeft _ _ _ q1218 _ q1220)
   let q1222 := HeckeWeil.Money.scale 163262464 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q166
   let q1223 := HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1222 + q1218 + q232
   have q1224 := HeckeWeil.Money.payScale 181193554738061313024977710965267937236090880000000000000000000000000000000000000000000000000000000018119355473806131302497771096526793723609088 10000 q1223 (q167 + q1218 + q232) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q1221
   have q1225 := HeckeWeil.Money.payLeaf 125603372144424102188914549241123734092058198016 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000125603372144424102188914549241123734092058198016 1
   have q1226 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1225
   have q1227 := HeckeWeil.Money.payLeft _ _ _ q1218 _ (HeckeWeil.Money.payLeft _ _ _ q1222 _ q1226)
   let q1228 := HeckeWeil.Money.scale 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000251206744288848204377829098482247468184116396032 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1222
   let q1229 := q1228 + q1218
   have q1230 := HeckeWeil.Money.payScale 181193554738061313024977710965267937236090880000000000000000000000000000000000000000000000000000000018119355473806131302497771096526793723609088 6932 q1223 (q1229 + q232) 1
     (HeckeWeil.Money.payLeft _ _ _ q232 _ q1227)
   have q1231 := HeckeWeil.Money.payLt _ _ _ _ _ _ q1224 q1230 HeckeWeil.Money.LogConst.upper
   have q1232 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) _ q85
   have q1233 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q1232
   have q1234 := HeckeWeil.Money.payRight _ _ _ q1229 _ (HeckeWeil.Money.payRight _ _ _ q231 _ q1233)
   have q1235 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999983978358548107352130655000858860306239360088136385 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q230 _ q197)
   have q1236 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _
     (HeckeWeil.Money.payRight _ _ _ q193 _ q1235)
   have q1237 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1234 (HeckeWeil.Money.payRight _ _ _ q1229 _ q1236) (@HeckeWeil.Money.DB.logPosLe _ q44 (@Real.exp_pos _) q222)
   have q1238 := HeckeWeil.Money.payRight _ _ _ q192 _ (HeckeWeil.Money.payLeaf 369115136 369115136 q53)
   let q1239 := q230 + q57
   have q1240 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999983978358548107352130655000858860306239360088136385 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q1239) _ q1238
   have q1241 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ q1240
   have q1242 := HeckeWeil.Money.payRight _ _ _ q1228 _ (@HeckeWeil.Money.payLeft 369115136 _ _ q1217 q40 (@HeckeWeil.Money.payRight 369115136 _ _ q39 q40 (@HeckeWeil.Money.payLeft 369115136 q63 _ q233 q40
     (HeckeWeil.Money.payLeaf 0 369115136 q40))))
   let q1243 := q192 + q54
   have q1244 := HeckeWeil.Money.payLeft _ _ _ (q1243 + (HeckeWeil.Money.scale 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999983978358548107352130655000858860306239360088136385 (Real.log
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1239) + (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))) _ q1242
   have q1245 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1229 _ q1241) q1244 q1202
   have q1246 := HeckeWeil.Money.payLeaf 0 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999983978358548107352130655000858860306239360088136385 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q1247 := HeckeWeil.Money.payRight _ _ _ q1243 _ (HeckeWeil.Money.payLeft _ _ _ q1239 _ q1246)
   have q1248 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _ q1247
   let q1249 := q39 + (HeckeWeil.Money.scale 369115136 q40 + q233)
   let q1250 := q1249 + q1217
   have q1251 := HeckeWeil.Money.payRight _ _ _ (q1228 + q1250) _ q1248
   have q1252 := HeckeWeil.Money.payLeaf 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999984229565292396200335032829957342553707544204532417 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999983978358548107352130655000858860306239360088136385
     (Real.log 1)
   have q1253 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163262464 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q165 _ q1252)
   have q1254 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000251206744288848204377829098482247468184116396032 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1253
   let q1255 := q1243 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q1239) + (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   have q1256 := HeckeWeil.Money.payLeft _ _ _ q1255 _ (HeckeWeil.Money.payLeft _ _ _ q1250 _ q1254)
   have q1257 := HeckeWeil.Money.payLt _ _ _ _ _ _ q1251 q1256 q1115
   have q1258 := HeckeWeil.Money.stepLT _ _ _ q1237 (HeckeWeil.Money.stepLT _ _ _ q1245 q1257)
   have q1260 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 125603372144424102188914549241123734092058198016 _ q230 q57 q55 q202)
   have q1261 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _
     (HeckeWeil.Money.payRight _ _ _ q1243 _ q1260)
   let q1262 := q165 + HeckeWeil.Money.scale 3623871094761226260499554219305358744721817599999999999999999999999999999999999999999999999999999968207923840503552465687830816202859946904292668802 (Real.log 1)
   let q1263 := HeckeWeil.Money.scale 16077231634486285080181062302863837963783612608512 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1262
   let q1264 := HeckeWeil.Money.scale 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1263 + q1250
   have q1265 := HeckeWeil.Money.payLeaf 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000125603372144424102188914549241123734092058198016 125603372144424102188914549241123734092058198016 1
   have q1266 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1265
   have q1267 := HeckeWeil.Money.payLeft _ _ _ q1250 _ (HeckeWeil.Money.payLeft _ _ _ q1263 _ q1266)
   have q1268 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1264 _ q1261) (HeckeWeil.Money.payLeft _ _ _ q1255 _ q1267)
   have q1269 := HeckeWeil.Money.payLeaf 163262464 16077231634486285080181062302863837963783449346048 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1270 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000251206744288848204377829098482247468184116396032 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q1262 _ q1269)
   have q1271 := HeckeWeil.Money.payLeft _ _ _ q1255 _ (HeckeWeil.Money.payLeft _ _ _ q1250 _ q1270)
   let q1272 := HeckeWeil.Money.scale 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000251206744288848204377829098482247468184116396032 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 163262464 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q1262) + q1250 + q1255
   have q1273 := HeckeWeil.Money.payScale 125603372144424102188914549241123734092058198016 128 q1272
     (HeckeWeil.Money.scale 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000251206744288848204377829098482247468184116396032 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1263 + q1250 + q1255) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1271
   have q1274 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1268 (HeckeWeil.Money.payNeg _ _ _ _ q1273)
   let q1275 := q1243 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q58) + (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   have q1276 := HeckeWeil.Money.payScale 369115136 340282366920938463463374607431768211456 (q1264 + q1275) q1272 q321 q1274
   have q1277 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3623871094761226260499554219305358744721817599999999999999999999999999999999999999999999999999999968207923840503552465687830816202859946904292668802 (Real.log 1)) _
     (HeckeWeil.Money.payLeaf 0 369115136 q45)
   have q1278 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16077231634486285080181062302863837963783612608512 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1277
   have q1279 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1278
   have q1280 := HeckeWeil.Money.payLeft _ _ _ q1275 _ (HeckeWeil.Money.payLeft _ _ _ q1250 _ q1279)
   have q1281 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1276 q1280 (@HeckeWeil.Money.Bridge.tangent _ q45 q55 (@HeckeWeil.Money.Bridge.right q45) 128 (HeckeWeil.Money.DB.mulPP _ _ q215 q223))
   have q1282 := HeckeWeil.Money.payLeaf 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999984103961920251776232843915408101429973452146334401 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999984103961920251776232843915408101429973452146334401
     (Real.log 1)
   have q1283 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16077231634486285080181062302863837963783612608512 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q46 _ q1282)
   have q1284 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1283
   have q1285 := HeckeWeil.Money.payLeft _ _ _ q1275 _ (HeckeWeil.Money.payLeft _ _ _ q1250 _ q1284)
   have q1286 := HeckeWeil.Money.payLeaf 16077231634486285080181062302863837963783612608512 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999984103961920251776232843915408101429973452146334401
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1287 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q47 _ q1286)
   have q1288 := HeckeWeil.Money.payLeft _ _ _ q1275 _ (HeckeWeil.Money.payLeft _ _ _ q1250 _ q1287)
   let q1289 := HeckeWeil.Money.scale 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1811935547380613130249777109652679372360908800000000000000000000000000000000000000000000000000000000181193554738061313024977710965267937235758942913
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q47)
   let q1290 := q1289 + q1250
   have q1291 := HeckeWeil.Money.payScale 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999984103961920251776232843915408101429973452146334401 1
     (HeckeWeil.Money.scale 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 16077231634486285080181062302863837963783612608512 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q47) + q1250 + q1275) (q1290 + q1275) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1288
   have q1292 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _
     (@HeckeWeil.Money.payRight 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999984103961920251776232843915408101429973452146334401 _ q59 q1243 _
     (@HeckeWeil.Money.payLeft 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999984103961920251776232843915408101429973452146334401 _ _ q58 _
     (@HeckeWeil.Money.payLeaf 0 1811935547380613130249777109652679372360908799999999999999999999999999999999999999999999999999999984103961920251776232843915408101429973452146334401 _)))
   have q1293 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1291 (HeckeWeil.Money.payRight _ _ _ q1290 _ q1292)
   have q1294 := HeckeWeil.Money.payLt _ _ _ _ _ _ q1285 q1293 q1104
   have q1295 := HeckeWeil.Money.payLeaf 1811935547380613130249777109652679372360908800000000000000000000000000000000000000000000000000000000181193554738061313024977710965267937235744746177 14196736 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1296 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q47 _ q1295)
   let q1297 := q60 + (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   have q1298 := HeckeWeil.Money.payLeft _ _ _ q1297 _ (HeckeWeil.Money.payLeft _ _ _ q1250 _ q1296)
   let q1299 := HeckeWeil.Money.scale 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1811935547380613130249777109652679372360908800000000000000000000000000000000000000000000000000000000181193554738061313024977710965267937235744746177
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q47)
   have q1300 := HeckeWeil.Money.payScale 7098368 2 (q1299 + q1250 + q1297) (q1290 + q1297) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1298
   have q1301 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))))) _
     (@HeckeWeil.Money.payLeft 7098368 _ q1243 q59 q51 (@HeckeWeil.Money.payLeft 7098368 q52 q192 q54 q51 (@HeckeWeil.Money.payLeaf 7098368 7098368 q51)))
   have q1302 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1300 (HeckeWeil.Money.payRight _ _ _ q1290 _ q1301)
   have q1303 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 q36) _ (HeckeWeil.Money.payLeaf 7098368 7098368 q33)
   have q1304 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14196736 (Real.log q24)) _ q1303
   have q1305 := HeckeWeil.Money.payRight _ _ _ q1299 _ (HeckeWeil.Money.payRight _ _ _ q1249 _ q1304)
   have q1308 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log q24)
   have q1309 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 q33 + HeckeWeil.Money.scale 7098368 q36) _ q1308
   have q1310 := HeckeWeil.Money.payRight _ _ _ q1299 _ (HeckeWeil.Money.payRight _ _ _ q1249 _ q1309)
   have q1311 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q96
   have q1312 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))) _ q1311
   have q1313 := HeckeWeil.Money.payRight _ _ _ (q1299 + (q1249 + (q28 + (HeckeWeil.Money.scale 14196736 q33 + HeckeWeil.Money.scale 7098368 q36)))) _ (HeckeWeil.Money.payRight _ _ _ q60 _ q1312)
   have q1319 := fun (q1314 : 0 < q29) (q1315 : 0 ≤ s) => have q1318 := (fun (q1316 : q24 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q1315 q1316) q1314 :); (HeckeWeil.Money.refuteLe _ _ q1318 :)
   have q1321 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 20)
   have q1322 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 20
   have q1323 := HeckeWeil.Money.NormLemma.qp_pow 9 0 21 999999999999999999999 0 rfl
   have q1324 := HeckeWeil.Money.NormLemma.tr _ _ _ q1321 (HeckeWeil.Money.NormLemma.tr _ _ _ q1322 q1323)
   have q1325 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 21) q1324
   have q1326 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q1325
   have q1327 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)
   have q1328 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 21) (HeckeWeil.Money.NormLemma.tr _ _ _ q1326 q1327)
   have q1329 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q24) q1328
   let q1332 := q60 + (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 152587890624 0)) + (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0)) + HeckeWeil.Money.scale 298131456 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)))))
   have q1333 := HeckeWeil.Money.payLeft _ _ _ q1332 _ (@HeckeWeil.Money.payRight 7098368 _ _ q1299 q33 (@HeckeWeil.Money.payRight 7098368 q38 _ q1249 q33 (@HeckeWeil.Money.payRight 7098368 q37 _ q28 q33 q1303)))
   have q1334 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 369115136 q40) _ (HeckeWeil.Money.payLeaf 0 7098368 (Real.log q29))
   have q1335 := HeckeWeil.Money.payLeft _ _ _ q38 _ (HeckeWeil.Money.payRight _ _ _ q39 _ q1334)
   have q1336 := HeckeWeil.Money.payLeft _ _ _ q1332 _ (HeckeWeil.Money.payRight _ _ _ q1289 _ q1335)
   have q1337 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payScale 7098368 2 _ _ _ (@HeckeWeil.Money.payLeft 14196736 _ _ q1332 _ (@HeckeWeil.Money.payLeft 14196736 q1299 q1289 _ _ q1296))) q1336
   let q1345 := q264 + HeckeWeil.Money.scale 2 q31
   let q1346 := HeckeWeil.Money.scale 2 q32 + q246
   let q1347 := q1345 + q1346
   have q1348 := HeckeWeil.Money.payLeft _ _ _ q1347 _ (@HeckeWeil.Money.payRight 2 _ _ q253 q30 (@HeckeWeil.Money.payRight 2 q254 _ q268 q30 (@HeckeWeil.Money.payLeaf 0 2 q30)))
   let q1349 := HeckeWeil.Money.scale 4 q19
   have q1350 := HeckeWeil.Money.payRight _ _ _ q1349 _ (@HeckeWeil.Money.payLeft 2 q268 _ q254 q29 (@HeckeWeil.Money.payLeaf 4 2 q29))
   have q1351 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ q1347 q19 (@HeckeWeil.Money.payLeft 2 q253 _ _ q19 (@HeckeWeil.Money.payLeaf 2 2 q19))) (HeckeWeil.Money.payLeft _ _ _ q1347 _ q1350)
   have q1353 := HeckeWeil.Money.payLeft _ _ _ q1346 _ (@HeckeWeil.Money.payRight 2 q261 _ q264 q31 (@HeckeWeil.Money.payLeaf 0 2 q31))
   let q1354 := q1349 + (HeckeWeil.Money.scale 6 q29 + q254)
   have q1355 := HeckeWeil.Money.payRight _ _ _ q1354 _ (@HeckeWeil.Money.payLeft 2 q265 _ q1346 q22 (@HeckeWeil.Money.payLeft 2 q264 _ q261 q22 (@HeckeWeil.Money.payLeaf 2 2 q22)))
   let q1356 := HeckeWeil.Money.scale 4 q22 + q261
   have q1357 := HeckeWeil.Money.payLeft _ _ _ (q1356 + q1346) _ (@HeckeWeil.Money.payRight 2 _ _ q1349 q29 (@HeckeWeil.Money.payLeft 2 _ _ q254 q29 (@HeckeWeil.Money.payLeaf 6 2 q29)))
   have q1359 := HeckeWeil.Money.payRight _ _ _ q1356 _ (@HeckeWeil.Money.payLeft 2 q271 _ q246 q32 (@HeckeWeil.Money.payLeaf 0 2 q32))
   have q1360 := HeckeWeil.Money.payRight _ _ _ (q1349 + (HeckeWeil.Money.scale 8 q29 + q254)) _ q1359
   have q1361 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8 q29) _ (HeckeWeil.Money.payLeaf 0 2 q30)
   have q1362 := HeckeWeil.Money.payLeft _ _ _ (q1356 + q272) _ (HeckeWeil.Money.payRight _ _ _ q1349 _ q1361)
   let q1363 := HeckeWeil.Money.scale 2 q30
   let q1364 := HeckeWeil.Money.scale 8 q29 + q1363
   have q1365 := HeckeWeil.Money.payRight _ _ _ (q1349 + q1364) _ (@HeckeWeil.Money.payLeft 2 q1356 _ q272 q31 (@HeckeWeil.Money.payRight 2 q261 _ _ q31 (@HeckeWeil.Money.payLeaf 0 2 q31)))
   let q1368 := q253 + q1364
   have q1369 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q22 + HeckeWeil.Money.scale 2 q31) _ (@HeckeWeil.Money.payRight 2 q246 _ q271 q50 (@HeckeWeil.Money.payLeaf 4 2 q50))
   have q1371 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q31) _ (HeckeWeil.Money.payLeaf 2 2 q22)
   have q1372 := HeckeWeil.Money.payLeft _ _ _ (q271 + HeckeWeil.Money.scale 6 q50) _ q1371
   have q1373 := HeckeWeil.Money.payRight _ _ _ q1368 _ (@HeckeWeil.Money.payRight 2 _ q286 q1345 q50 (@HeckeWeil.Money.payRight 2 _ _ q271 q50 (@HeckeWeil.Money.payLeaf 6 2 q50)))
   have q1375 := HeckeWeil.Money.payRight _ _ _ q1345 _ (@HeckeWeil.Money.payRight 4 q246 _ q271 q50 (@HeckeWeil.Money.payLeaf 4 4 q50))
   have q1376 := HeckeWeil.Money.payScale 1 4 (q1368 + (q1345 + q272)) (q1368 + (q1345 + q286)) q50 (HeckeWeil.Money.payRight _ _ _ q1368 _ q1375)
   have q1377 := HeckeWeil.Money.payRight _ _ _ q1345 _ (@HeckeWeil.Money.payLeft 1 q271 _ q246 q32 (@HeckeWeil.Money.payLeaf 0 1 q32))
   let q1379 := q1345 + q249
   have q1380 := HeckeWeil.Money.payLeft _ _ _ q1379 _ (@HeckeWeil.Money.payRight 4 _ q1364 q253 q29 (@HeckeWeil.Money.payLeft 4 q268 _ q1363 q29 (@HeckeWeil.Money.payLeaf 4 4 q29)))
   let q1381 := q253 + (q268 + q1363)
   have q1382 := HeckeWeil.Money.payScale 1 4 (q1381 + q1379) (q1368 + q1379) q29 q1380
   have q1383 := HeckeWeil.Money.payRight _ _ _ q1345 _ (@HeckeWeil.Money.payLeft 1 _ _ q246 q32 (@HeckeWeil.Money.payLeaf 1 1 q32))
   have q1388 := fun (q1338 : q30 = q30) (q1339 : q31 = q31) (q1340 : q32 = q32) (q1341 : q19 ≤ q50) (q1342 : q22 ≤ q50) (q1343 : q246 < q32) => have q1352 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1348 q1351
     (HeckeWeil.Money.weakenEq _ _ q1338) :); have q1358 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1354 _ q1353) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1355 q1357) (HeckeWeil.Money.weakenEq _ _ q1339) :);
     have q1366 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1360 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1362 q1365) (HeckeWeil.Money.weakenEq _ _ q1340) :); have q1367 := (HeckeWeil.Money.stepLL _ _ _ q1352
     (HeckeWeil.Money.stepLL _ _ _ q1358 q1366) :); have q1370 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ _ q19 (@HeckeWeil.Money.payLeft 2 q253 q1349 q1364 q19 (@HeckeWeil.Money.payLeaf 2 2 q19)))
     (HeckeWeil.Money.payRight _ _ _ q1368 _ q1369) q1341 :); have q1374 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1368 _ q1372) q1373 q1342 :); have q1378 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1376
     (HeckeWeil.Money.payRight _ _ _ q1368 _ q1377) q1343 :); have q1387 := (fun (q1344 : q268 < q32) => have q1384 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1382 (HeckeWeil.Money.payRight _ _ _ q1381 _ q1383) q1344 :);
     have q1385 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1370 q1374) (HeckeWeil.Money.stepTT _ _ _ q1378 q1384) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1367 q1385) :) :);
     (HeckeWeil.Money.refuteLt _ _ q1387 :)
   have q1392 := HeckeWeil.Money.payLeaf 149065728 149065728 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q1393 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 28393472 (Real.log (HeckeWeil.Money.NormLemma.qp 3124 0))) _ q1392
   have q1394 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 152587890624 0))) _ q1393
   have q1395 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)) + HeckeWeil.Money.scale 7098368 (Real.log (HeckeWeil.Money.NormLemma.qp 476837158203124 0)))) _ q1394
   let q1396 := q1289 + q66
   have q1397 := HeckeWeil.Money.payRight _ _ _ q1396 _ (HeckeWeil.Money.payRight _ _ _ q60 _ q1395)
   let q1398 := q1396 + q61
   have q1399 := HeckeWeil.Money.payScale 36393 4096 q1398 (q1396 + q1332) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q1397
   have q1400 := HeckeWeil.Money.payLeaf 1811935547380613130249777109652679372360908800000000000000000000000000000000000000000000000000000000181193554738061313024977710965267937235758942913 346133823 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1401 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 1256033721444241021889145492411237340920581980160000000000000000000000000000000000000000000000000000125603372144424102188914549241123734092058198016 1 + HeckeWeil.Money.scale 125603372144424102188914549241123734092058198016
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q47 _ q1400)
   have q1402 := HeckeWeil.Money.payLeft _ _ _ q61 _ (HeckeWeil.Money.payLeft _ _ _ q66 _ q1401)
   have q1403 := HeckeWeil.Money.payScale 36393 9511 q1398 q67 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1402
   have q1404 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1399 q1403 q1204
   have q1408 := fun (q26 : ¬(2 * g * (q19 + q27 + (q22 + q27)) + q14) / (a * Param.P u) ≤ s / OfScientific.ofScientific 1 false 200) => have q800 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q799 q26) :);
     have q801 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.DB.Same.pos s _
     (@HeckeWeil.Money.DB.scaleSame 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 s) hs)
     (HeckeWeil.Money.relax _ _ q800) :); have q1128 := (HeckeWeil.Money.protectCut _ q1091 q1104 q1115 q1118 (HeckeWeil.Money.DB.mulLogP _ _ q1117) (HeckeWeil.Money.DB.mulLogP _ _ q1119) (HeckeWeil.Money.DB.mulLogP _ _ q801)
     (@HeckeWeil.Money.DB.logPosLt _ q336 (@HeckeWeil.Money.DB.Same.pos s _
     (@HeckeWeil.Money.DB.scaleSame 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 s) hs) q800)
     (@HeckeWeil.Money.DB.mulLogP _ s (@HeckeWeil.Money.DB.Same.pos s _
     (@HeckeWeil.Money.DB.scaleSame 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 s) hs)) q1120 q1121 q1122 q1123 q1124 q1125 q1126 q1127
     (Real.log_inv q327) :); have q1129 := (HeckeWeil.Money.protectCut _ q855 q1128 (HeckeWeil.Money.protectCut _ q773 q801 q803) :); have q1130 := (HeckeWeil.Money.protectCut _ q826 (HeckeWeil.Money.NormLemma.rr q313) q847 q1129 :);
     have q1131 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q313) _ q811 _ (@HeckeWeil.Money.Bridge.dyadic _ q312 q315 (@HeckeWeil.Money.Bridge.right q312) 1) (HeckeWeil.Money.protectCut _ q773 q801 q803) q1130 :);
     have q1186 := (HeckeWeil.Money.protectCut _ q1184 (HeckeWeil.Money.DB.mulScale 1 0 q311) (HeckeWeil.Money.NormLemma.rr q313) q1185 q847 q1117 q1129 :); have q1187 := (HeckeWeil.Money.DB.Same.pos
     (HeckeWeil.Money.DB.scaleSame 1 0 q311) q1186 :); have q1206 := (HeckeWeil.Money.protectCut _ q767 q1131 (HeckeWeil.Money.DB.mulLogP _ _ q1187) (HeckeWeil.Money.DB.mulLogP _ _ q1186) q1104 (@HeckeWeil.Money.Bridge.tangent _ q45 q55
     (@HeckeWeil.Money.Bridge.right q45) 128 (HeckeWeil.Money.DB.mulPP _ _ q215 q223)) q1115 q224 (HeckeWeil.Money.DB.mulLogP _ _ q189) (HeckeWeil.Money.DB.mulLogP _ _ q1119) q1201 (HeckeWeil.Money.DB.mulLogP _ _ q801)
     (@HeckeWeil.Money.DB.logPosLt _ q336 (@HeckeWeil.Money.DB.Same.pos s _
     (@HeckeWeil.Money.DB.scaleSame 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 s) hs) q800)
     (@HeckeWeil.Money.DB.mulLogP _ s (@HeckeWeil.Money.DB.Same.pos s _
     (@HeckeWeil.Money.DB.scaleSame 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 s) hs))
     (HeckeWeil.Money.DB.mulLogP _ _ q1200) q1202 (HeckeWeil.Money.DB.rpLog _ _ _ q169 q170) q1203 (@HeckeWeil.Money.DB.logPosLe _ q44 (@Real.exp_pos _) q222) q1204 q1122 q1123 q1127 HeckeWeil.Money.LogConst.upper Real.log_one
     (@Real.log_exp _) q1205 (HeckeWeil.Money.DB.powLog q35 40) (HeckeWeil.Money.DB.powLog q35 52) (Real.log_inv q327) (HeckeWeil.Money.DB.powLog q35 100) :); have q1213 := (HeckeWeil.Money.protectCut _ q1212 q1186
     (HeckeWeil.Money.relax _ _ hg) :); have q1214 := (HeckeWeil.Money.protectCut _ q296 (HeckeWeil.Money.NormLemma.rr q30) (HeckeWeil.Money.NormLemma.rr q31) (HeckeWeil.Money.NormLemma.rr q32) q302 (@HeckeWeil.Money.Translate.yes _ _
     (@HeckeWeil.Money.Translate.r_le q22 _ q22 q50 (@HeckeWeil.Money.NormLemma.rr q22) q300) (@And.right _ _ hc)) q189 (HeckeWeil.Money.protectCut _ q309 q1206 q1213) :); have q1215 := (HeckeWeil.Money.weakenEq _ _
     (HeckeWeil.Money.DB.mulLogP _ _ q1214) :); have q1216 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q232 _ q229) q238 q1215 :); have q1259 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepLT _ _ _ q1216 q1231) q1258 :); have q1306 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1302 (HeckeWeil.Money.payLeft _ _ _ q1297 _ q1305) q1206 :); have q1307 := (HeckeWeil.Money.stepLT _ _ _ q1281
     (HeckeWeil.Money.stepTT _ _ _ q1294 q1306) :); have q1320 := (HeckeWeil.Money.protectCut _ q1319 q1214 (HeckeWeil.Money.relax _ _ hs) :); have q1330 := (HeckeWeil.Money.DB.logPosLe _ _ q1320
     (HeckeWeil.Money.Translate.yes _ _ q1329 hi) :); have q1331 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1297 _ q1310) q1313 q1330 :); have q1389 := (HeckeWeil.Money.protectCut _ q1388
     (HeckeWeil.Money.NormLemma.rr q30) (HeckeWeil.Money.NormLemma.rr q31) (HeckeWeil.Money.NormLemma.rr q32) q302 (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le q22 _ q22 q50 (HeckeWeil.Money.NormLemma.rr q22) q300)
     (@And.right _ _ hc)) (HeckeWeil.Money.protectCut _ q309 q1206 q1213) :); have q1390 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q32) _ q268 _ (@HeckeWeil.Money.Bridge.dyadic _ q29 _
     (@HeckeWeil.Money.Bridge.right q29) 2) q1213 q1389 :); have q1391 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1333 q1337 q1390 :); have q1405 := (HeckeWeil.Money.stepLL _ _ _ q1331 (HeckeWeil.Money.stepLL _ _ _ q1391 q1404) :);
     have q1406 := (HeckeWeil.Money.stepTT _ _ _ q1259 (HeckeWeil.Money.stepTL _ _ _ q1307 q1405) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q227 q1406) :)
   have q1409 := Eq.mpr (id q25) (Classical.byContradiction q1408)
   have q1410 := Eq.mpr (id q18) (Eq.mpr (id q20) (Eq.mpr (id q23) q1409))
   have q1411 := Eq.mpr (id q13) (Eq.mpr (id q16) (Eq.mpr (id q17) q1410))
   have q1412 := @id (∫ (t : ℝ), proxy u s g a (c₀ t) (c t) (D t) ∂q10 ≤ s / OfScientific.ofScientific 1 false 200) (Eq.mpr (id q12) q1411)
   exact @And.intro (IntegrableOn (fun t => proxy u s g a (c₀ t) (c t) (D t)) I volume) _ (Integrable.div_const q9 (a * Param.P u)) q1412)

variable {n k : ℕ} {s : ℝ}

/-- Comparison before crossing, in raw units s. -/
def Ahead (s z : ℝ) (c : Step n k → Bool → ℝ) :=
  target * s ≤ n * (z - s / 1e50) - width * ∑ i, ∑ b, c i b

lemma ahead (hm : MeasurableSet I) (hi : volume.real I ≤ 1e21)
    (hd : Dimensions n k) (hs : 0 < s)
    {z : ℝ → ℝ} (zi : IntegrableOn z I volume)
    (hz : s / 1e10 ≤ ∫ t in I, z t)
    {c : Step n k → Bool → ℝ → ℝ}
    (hc : ∀ i b, SmallIntegral I (c i b) (s / 1e200)) :
    ∃ t ∈ I, Ahead s (z t) (fun i b => c i b t) := by
  have j (i) : Integrable (fun t => ∑ b, c i b t) (volume.restrict I) :=
    integrable_finsetSum _ (fun _ _ => (hc i _).1)
  have js := integrable_finsetSum Finset.univ (fun i _ => j i)
  by_contra! h
  have h' (t) (ht : t ∈ I) : n * z t ≤
      (target * s + n * (s / 1e50)) + width * ∑ i, ∑ b, c i b t := by
    specialize h t ht
    unfold Ahead at h
    linarith only [h]
  have k₁ := setIntegral_mono_on (zi.integrable.const_mul n)
    ((integrable_const _).add (js.const_mul width)) hm h'
  simp only [Pi.add_apply] at k₁
  rw [integral_const_mul, integral_add (integrable_const _) (js.const_mul width),
    setIntegral_const, smul_eq_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ => j i)] at k₁
  have k₂ : (∑ i, ∫ t in I, ∑ b, c i b t) ≤ ∑ _ : Step n k, ∑ _ : Bool, s / 1e200 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [integral_finsetSum _ (fun b _ => (hc i b).1)]
    exact Finset.sum_le_sum (fun b _ => (hc i b).2)
  simp only [Step, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, hd.blocks, hd.digits] at k₂
  rw [hd.blocks] at k₁
  have h₃ := mul_le_mul_of_nonneg_right hi
    (show 0 ≤ target * s + 1e100 * (s / 1e50) by unfold target; positivity)
  unfold target at h₃ k₁
  unfold width cutoff at k₁
  linarith only [hs, hz, k₁, k₂, h₃]

end Assembly
end OAI.NumberTheory.ShaFiniteness
