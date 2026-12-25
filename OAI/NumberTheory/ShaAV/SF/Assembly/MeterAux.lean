-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Trial
public import OAI.NumberTheory.ShaFiniteness.Flags.Reading
import OAI.NumberTheory.ShaFiniteness.Flags.ScaledRead
import OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip
import OAI.NumberTheory.HeckeWeil.AR.ClipMetric

/- Modified from ShaFiniteness.Assembly.MeterAux; see also credits in ShaFiniteness. -/

/-!
# Auxiliary estimates on reading flags at a normalized site
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : ParamV} {n k : ℕ}
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

variable (s : Site w B)

theorem ch_signalV {M} (l : LayoutV u M) : s.meter.Ch l.y.bits (signalV s l) :=
  (s.meter.ch_read l.y.balanced l.y.dep).dil _

theorem len_signalV {M} (l : LayoutV u M) : len (signalV s l) = 0 := by
  simp [signalV, len_dil normer_posV.le]

def tailV (u : ParamV) := 1 / (u.Y : ℝ) ^ 15

omit [FlagTheory] in
lemma tail_boundV : tailV u ≤ tail := by unfold tail; (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 : ℝ := Nat.cast u.Y
                                                       let q3 := Real.log q2
                                                       let q4 := Real.log (q2 ^ 15)
                                                       have q5 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 543125 q4) _ (HeckeWeil.Money.payLeaf 0 8146875 q3)
                                                       have q6 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 543125 (Real.log 1)) _ q5
                                                       have q7 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 564741374999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1 + (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999579460000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q6
                                                       let q8 := (q2 ^ 15)⁻¹
                                                       let q9 := HeckeWeil.Money.scale 543125 (Real.log q8) + (HeckeWeil.Money.scale 8146875 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999)))
                                                       let q10 := q9 + (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 82718061255302767487140869206996285356581211090087890624 0)) + HeckeWeil.Money.scale 2172500 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))))
                                                       let q11 := HeckeWeil.Money.scale 543125 q4 + HeckeWeil.Money.scale 0 q3
                                                       let q12 := HeckeWeil.Money.scale 543125 (Real.log 1) + q11
                                                       let q13 := HeckeWeil.Money.scale 564741374999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1 + (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999579460000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q12
                                                       let q14 := HeckeWeil.Money.scale 543125 (Real.log 1) + (HeckeWeil.Money.scale 543125 q4 + HeckeWeil.Money.scale 8146875 q3)
                                                       let q15 := HeckeWeil.Money.scale 564741374999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1 + (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999579460000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q14 + q10
                                                       have q16 := HeckeWeil.Money.payScale 543125 15 (q13 + q10) q15 q3 (HeckeWeil.Money.payLeft _ _ _ q10 _ q7)
                                                       have q17 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q3) _ (HeckeWeil.Money.payLeaf 543125 543125 q4)
                                                       have q18 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 543125 (Real.log 1)) _ q17
                                                       have q19 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 564741374999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1 + (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999579460000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q18
                                                       have q20 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q2 15)
                                                       have q21 := HeckeWeil.Money.payLe _ _ _ _ _ _ q16 (HeckeWeil.Money.payLeft _ _ _ q10 _ q19) q20
                                                       have q22 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8146875 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999))) _ (HeckeWeil.Money.payLeaf 0 543125 (Real.log q8))
                                                       have q23 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 82718061255302767487140869206996285356581211090087890624 0)) + HeckeWeil.Money.scale 2172500 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q22
                                                       have q24 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 564741374999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1 + (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999579460000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 543125 (Real.log 1) + (HeckeWeil.Money.scale 1086250 q4 + HeckeWeil.Money.scale 0 q3))) _ q23
                                                       have q25 := HeckeWeil.Money.weakenEq _ _ (Real.log_inv (q2 ^ 15 :))
                                                       have q26 := HeckeWeil.Money.payLe _ _ _ _ _ _ q24 (@HeckeWeil.Money.payNeg 543125 _ _ q4 (@HeckeWeil.Money.payLeft 543125 q13 _ _ q4 q19)) q25
                                                       let q27 := HeckeWeil.Money.scale 0 (Real.log q8)
                                                       let q28 := q27 + (HeckeWeil.Money.scale 8146875 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 82718061255302767487140869206996285356581211090087890624 0)) + HeckeWeil.Money.scale 2172500 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))))
                                                       have q29 := HeckeWeil.Money.payLeaf 564659906249999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 81468750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                       have q30 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999579460000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q29
                                                       have q31 := HeckeWeil.Money.payLeft _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q12 _ q30)
                                                       let q32 := HeckeWeil.Money.scale 564659906249999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1 + (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999579460000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q12
                                                       let q33 := q32 + q28
                                                       have q34 := HeckeWeil.Money.payScale 8146875 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q33 (q13 + q28) 1 q31
                                                       have q35 := HeckeWeil.Money.payLeaf 8146875 8146875 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                       have q36 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999579460000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q35
                                                       have q37 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 564659906249999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1) _ q36
                                                       have q38 := HeckeWeil.Money.payLeft _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q12 _ q37)
                                                       have q39 := HeckeWeil.Money.payScale 8146875 1 q33
                                                         (HeckeWeil.Money.scale 564659906249999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1 + (HeckeWeil.Money.scale 16293750
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999579460000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q12 + q28)
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q38
                                                       have q40 := HeckeWeil.Money.payLe _ _ _ _ _ _ q34 q39 (@HeckeWeil.Money.flipEq _ _
                                                         (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                       have q41 := HeckeWeil.Money.stepLL _ _ _ q21 (HeckeWeil.Money.stepLL _ _ _ q26 q40)
                                                       have q42 := HeckeWeil.Money.payLeaf 8146875 8146875 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                       have q43 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999))) _ q42
                                                       have q44 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 82718061255302767487140869206996285356581211090087890624 0)) + HeckeWeil.Money.scale 2172500 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ (HeckeWeil.Money.payRight _ _ _ q27 _ q43)
                                                       have q45 := HeckeWeil.Money.payLe _ _ _ _ _ _ q38 (HeckeWeil.Money.payRight _ _ _ q32 _ q44) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                       have q46 := HeckeWeil.Money.payLeft _ _ _ q11 _ (HeckeWeil.Money.payLeaf 0 543125 (Real.log 1))
                                                       have q47 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 564659906249999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1 + (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999579460000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q46
                                                       have q48 := HeckeWeil.Money.payLeft _ _ _ (q27 + (HeckeWeil.Money.scale 16293750 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999))) + (HeckeWeil.Money.scale 1086250 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 82718061255302767487140869206996285356581211090087890624 0)) + HeckeWeil.Money.scale 2172500 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 95367431640624 0))))) _ q47
                                                       have q49 := HeckeWeil.Money.payLeaf 543125 543125 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                       have q50 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 82718061255302767487140869206996285356581211090087890624 0)) + HeckeWeil.Money.scale 2172500 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q49
                                                       have q51 := HeckeWeil.Money.payRight _ _ _ (q27 + (HeckeWeil.Money.scale 16293750 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999)))) _ q50
                                                       have q52 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q32 _ q51)
                                                       have q53 := HeckeWeil.Money.payLeaf 543125 543125 (Real.log (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999))
                                                       have q54 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16293750 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q53
                                                       have q55 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1086250 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 82718061255302767487140869206996285356581211090087890624 0)) + HeckeWeil.Money.scale 2172500 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ (HeckeWeil.Money.payRight _ _ _ q27 _ q54)
                                                       let q56 := HeckeWeil.Money.scale 0 (Real.log 1) + q11
                                                       let q57 := HeckeWeil.Money.scale 564659906249999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1 + (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999579460000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q56
                                                       have q58 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q48 q52) (HeckeWeil.Money.payRight _ _ _ q57 _ q55) (@HeckeWeil.Money.flipEq _ _
                                                         (@HeckeWeil.Money.LogConst.ratLog 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999))
                                                       have q59 := HeckeWeil.Money.payLeaf 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999579460000 43450000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have q60 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q59
                                                       have q61 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 564659906249999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1) _ q60
                                                       let q62 := q27 + (HeckeWeil.Money.scale 16293750 (Real.log (Real.exp
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 1086250 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999)))
                                                       let q63 := q62 + (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 82718061255302767487140869206996285356581211090087890624 0)) + HeckeWeil.Money.scale 2172500 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))))
                                                       have q64 := HeckeWeil.Money.payLeft _ _ _ q63 _ (HeckeWeil.Money.payLeft _ _ _ q56 _ q61)
                                                       let q65 := HeckeWeil.Money.scale 564659906249999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1 + (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999622910000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q56
                                                       let q66 := q65 + q63
                                                       have q67 := HeckeWeil.Money.payScale 543125 80 (q57 + q63) q66 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q64
                                                       have q68 := HeckeWeil.Money.payLeaf 543125 543125 (Real.log (HeckeWeil.Money.NormLemma.qp 82718061255302767487140869206996285356581211090087890624 0))
                                                       have q69 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2172500 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q68
                                                       have q70 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q69
                                                       have q71 := HeckeWeil.Money.payRight _ _ _ q65 _ (HeckeWeil.Money.payRight _ _ _ q62 _ q70)
                                                       have q72 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 543125 _ _ q57 _ (@HeckeWeil.Money.payRight 543125 _ _ _ _ q50)) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q67 q71)
                                                         (@HeckeWeil.Money.weakenEq _ _
                                                         (@HeckeWeil.Money.LogConst.splitLog 99999999999999999999999999999999999999999999999999999999999999999999999999999999 1 80 82718061255302767487140869206996285356581211090087890624 rfl))
                                                       have q73 := HeckeWeil.Money.stepLL _ _ _ q45 (HeckeWeil.Money.stepLL _ _ _ q58 q72)
                                                       have q74 := HeckeWeil.Money.payLeaf 2172500 2172500 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                       have q75 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 543125 (Real.log (HeckeWeil.Money.NormLemma.qp 82718061255302767487140869206996285356581211090087890624 0))) _ q74
                                                       have q76 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q75
                                                       have q77 := HeckeWeil.Money.payRight _ _ _ q65 _ (HeckeWeil.Money.payRight _ _ _ q62 _ q76)
                                                       let q78 := q62 + (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 82718061255302767487140869206996285356581211090087890624 0)) + HeckeWeil.Money.scale 4345000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))))
                                                       have q79 := HeckeWeil.Money.payScale 543125 4 q66 (q65 + q78) (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) q77
                                                       have q80 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q79 (@HeckeWeil.Money.payLeft 543125 q65 _ q78 _ (@HeckeWeil.Money.payRight 543125 q56 q12 _ _ q46))
                                                       have q81 := HeckeWeil.Money.payLe _ _ _ _ _ _ q71 q80 (@HeckeWeil.Money.weakenEq _ _
                                                         (@HeckeWeil.Money.LogConst.splitLog 82718061255302767487140869206996285356581211090087890624 95367431640624 4 0 rfl))
                                                       have q82 := HeckeWeil.Money.payLeaf 0 564659906249999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1
                                                       have q83 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999622910000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q82
                                                       have q84 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payLeft _ _ _ q12 _ q83)
                                                       let q85 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999622910000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q12 + q78
                                                       have q86 := HeckeWeil.Money.payScale 81468749999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999899943512 6931 q85
                                                         (HeckeWeil.Money.scale 564659906249999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1 + (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999622910000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q12 + q78) 1 q84
                                                       have q87 := HeckeWeil.Money.payLeaf 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999622910000 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999435120000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have q88 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q87
                                                       have q89 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q88
                                                       have q90 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payLeft _ _ _ q12 _ q89)
                                                       let q91 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1629374999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997999058030000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q12 + q78
                                                       have q92 := HeckeWeil.Money.payScale 81468749999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999899943512 10000 q85 q91 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) q90
                                                       have q93 := HeckeWeil.Money.payLt _ _ _ _ _ _ q86 q92 HeckeWeil.Money.LogConst.lower
                                                       have q94 := HeckeWeil.Money.payLeaf 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999478570000 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999579460000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have q95 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q94
                                                       have q96 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q95
                                                       have q97 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payLeft _ _ _ q12 _ q96)
                                                       let q98 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999478570000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q12 + q78
                                                       have q99 := HeckeWeil.Money.payScale 81468749999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999899957946 10000 q98 q91 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0)) q97
                                                       have q100 := HeckeWeil.Money.payLeaf 0 564741374999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1
                                                       have q101 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999478570000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q100
                                                       have q102 := HeckeWeil.Money.payLeft _ _ _ q78 _ (HeckeWeil.Money.payLeft _ _ _ q12 _ q101)
                                                       let q103 := HeckeWeil.Money.scale 564741374999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1 + (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999478570000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q12
                                                       have q104 := HeckeWeil.Money.payScale 81468749999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999899957946 6932 q98 (q103 + q78) 1 q102
                                                       have q105 := HeckeWeil.Money.payLt _ _ _ _ _ _ q99 q104 HeckeWeil.Money.LogConst.upper
                                                       have q106 := HeckeWeil.Money.stepLT _ _ _ q81 (HeckeWeil.Money.stepTT _ _ _ q93 q105)
                                                       have q107 := HeckeWeil.Money.NormLemma.qp_pos 0 99999999999999999999999999999999999999999999999999999999999999999999999999999999
                                                       have q108 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.qp_nat 14)
                                                       have q109 := HeckeWeil.Money.NormLemma.tr _ _ _ q108 (HeckeWeil.Money.NormLemma.rpnat q2 14)
                                                       have q110 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q2 15) q109
                                                       have q111 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q110)
                                                       have q112 := HeckeWeil.Money.NormLemma.tr _ _ _ q111 (HeckeWeil.Money.NormLemma.ti1' q8)
                                                       have q113 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (q2 ^ 15 :)) q112
                                                       have q114 := HeckeWeil.Money.Translate.rdiv 1 (OfScientific.ofScientific 1 false 80)
                                                       have q115 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                       have q116 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 80) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                         (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 79)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 79)
                                                         (@HeckeWeil.Money.NormLemma.qp_pow 9 0 80 99999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                       have q117 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q116
                                                       have q118 := HeckeWeil.Money.NormLemma.tr _ _ _ q117 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                       have q119 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 80) q118
                                                       have q120 := HeckeWeil.Money.NormLemma.qp_inv 99999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                       have q121 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q119) q120
                                                       have q122 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q121
                                                       have q123 := HeckeWeil.Money.NormLemma.tr _ _ _ q122 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                       have q124 := HeckeWeil.Money.Translate.r_le (tailV u) _ _ _ q113 (HeckeWeil.Money.NormLemma.tr _ _ _ q114 q123)
                                                       have q127 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                         (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                         (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                       have q128 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q127
                                                       have q129 := HeckeWeil.Money.NormLemma.tr _ _ _ q128 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                       have q130 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q129
                                                       have q131 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q130) (HeckeWeil.Money.NormLemma.rr q2)
                                                       have q132 := HeckeWeil.Money.Translate.yes _ _ q131 (ParamV.y_big u)
                                                       have q133 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q132
                                                       have q134 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 543125 (Real.log q8)) _ q43
                                                       have q135 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 82718061255302767487140869206996285356581211090087890624 0)) + HeckeWeil.Money.scale 4345000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 95367431640624 0)))) _ q134
                                                       let q136 := q9 + (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 99999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 543125 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 82718061255302767487140869206996285356581211090087890624 0)) + HeckeWeil.Money.scale 4345000 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))))
                                                       have q137 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 564741374999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1 + (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999478570000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q6
                                                       have q138 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q103 _ q135) (HeckeWeil.Money.payLeft _ _ _ q136 _ q137) q133
                                                       have q139 := HeckeWeil.Money.payLeaf 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999478570000 100890000 (Real.log
                                                         (HeckeWeil.Money.NormLemma.qp 1 0))
                                                       have q140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q139
                                                       have q141 := HeckeWeil.Money.payRight _ _ _
                                                         (HeckeWeil.Money.scale 564741374999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1) _ q140
                                                       have q142 := HeckeWeil.Money.payLeft _ _ _ q10 _ (HeckeWeil.Money.payLeft _ _ _ q14 _ q141)
                                                       let q143 := HeckeWeil.Money.scale 564741374999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999306508481672 1 + (HeckeWeil.Money.scale 8146875
                                                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 814687499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999478570000
                                                         (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q14
                                                       let q144 := q143 + q10
                                                       have q145 := HeckeWeil.Money.payScale 2500 40356 q144 q15 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q142
                                                       have q146 := HeckeWeil.Money.LogConst.powBound 95367431640624 1 869 40356 rfl
                                                       have q147 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 869 _ _ _ (@HeckeWeil.Money.payRight 2172500 q10 q136 _ _
                                                         (@HeckeWeil.Money.payRight 2172500 _ _ q9 _ q76))) q145 q146
                                                       have q150 := fun (q1 : ¬tailV u ≤ 1 / OfScientific.ofScientific 1 false 80) => have q125 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q124 q1) :);
                                                         have q126 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 543125 _ q78 q103 _ (@HeckeWeil.Money.payLeft 543125 _ q62 _ _ (HeckeWeil.Money.payRight _ _ _ q27 _ q54)))
                                                         (@HeckeWeil.Money.payRight 543125 _ _ q103 _ (@HeckeWeil.Money.payLeft 543125 _ _ _ _ (@HeckeWeil.Money.payLeft 543125 q27 _ _ _ (HeckeWeil.Money.payLeaf 0 543125 (Real.log q8)))))
                                                         (HeckeWeil.Money.DB.logPosLt _ _ q107 q125) :); have q148 := (HeckeWeil.Money.stepTL _ _ _ q126 (HeckeWeil.Money.stepLL _ _ _ q138 q147) :); have q149 := (HeckeWeil.Money.stepLT _ _ _
                                                         (HeckeWeil.Money.stepLL _ _ _ q41 q73) (HeckeWeil.Money.stepTT _ _ _ q106 q148) :); (HeckeWeil.Money.crash _ q149 :)
                                                       exact Classical.byContradiction q150)

/-- Relative clipping at the shrunken signal scale incurs a tiny Gaussian tail. -/
theorem dist_trim_leV (a : s.X) {r : TapeBits → u.Γ} (hr : Balanced r) :
    let x := dil (normerV u) (s.meter.read r)
    dist (cadd a x) (trim a (cadd a x)) ≤ tailV u := by
  intro x
  have hcut : -cutoff ≤ cutoff := by linarith [cutoff_pos]
  let y := clip x (-cutoff) cutoff
  have test : cadd a y ∈ Icc (shift a (-cutoff)) (shift a cutoff) := by
    have hc := inCap_clip x hcut
    rw [← cadd_anchor, ← cadd_anchor]
    exact ⟨cadd_mono le_rfl hc.1, cadd_mono le_rfl hc.2⟩
  apply ((projects_Icc (cadd a x) (monotone_shift a hcut)).dist_le test).trans
  apply (dist_cadd_le ..).trans
  rw [dist_self, zero_add]
  apply (sq_le_sq₀ dist_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                    let q3 : ℝ := Nat.cast u.Y
                                    let q4 := q3 ^ 15
                                    have q8 := fun (q2 : q4⁻¹ < 0) => have q7 := (fun (q5 : 0 ≤ q4) => have q6 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q4) q5 :); (HeckeWeil.Money.absurdLe _ _ q6 q2 :) :);
                                      (HeckeWeil.Money.refuteLe _ _ q7 :)
                                    have q9 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 14)
                                    have q10 := HeckeWeil.Money.NormLemma.tr _ _ _ q9 (HeckeWeil.Money.NormLemma.rpnat q3 14)
                                    have q11 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q3 15) q10
                                    have q12 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q11)
                                    have q13 := HeckeWeil.Money.NormLemma.tr _ _ _ q12 (HeckeWeil.Money.NormLemma.ti1' (q4⁻¹))
                                    have q14 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (q3 ^ 15 :)) q13
                                    have q15 := HeckeWeil.Money.Translate.r_le _ (tailV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q14
                                    have q17 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q3)
                                    have q18 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame q3 7) q17
                                    have q20 := fun (q1 : ¬0 ≤ tailV u) => have q16 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q15 q1) :); (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.protectCut _ q8 q16) q18 :)
                                    exact Classical.byContradiction q20))).mp
  have h := s.meter.law_dil_read hr (normer_posV (u := u)).le
  rw [s.normalized, ENNReal.ofReal_one, one_smul, ← ParamV.g] at h
  refine (gaussian_clip h cutoff_pos).trans ?_
  rw [Real.coe_toNNReal _ (by (set_option backward.isDefEq.respectTransparency false in
                               let q3 := (√(ParamV.g u))⁻¹
                               let q4 : ℝ := Nat.cast u.Y
                               let q5 := (q4 ^ 4)⁻¹
                               let q6 := q3 * q5
                               let q7 := q6 ^ 2
                               have q12 := fun (q2 : 0 < q7) (q8 : 0 ≤ q6) => have q11 := (fun (q9 : q6 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 1 q8 q9) q2 :); (HeckeWeil.Money.refuteLe _ _ q11 :)
                               let q14 := q7 * ParamV.g u
                               have q19 := fun (q13 : q14 < 0) (q15 : ParamV.g u ≤ 0) => have q18 := (fun (q16 : q7 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBB _ _ q16 q15) q13 :); (HeckeWeil.Money.refuteLe _ _ q18 :)
                               have q20 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.qp_nat 3)
                               have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ q20 (HeckeWeil.Money.NormLemma.rpnat q4 3)
                               have q22 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q4 4) q21
                               have q23 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q22)
                               have q24 := HeckeWeil.Money.NormLemma.tr _ _ _ q23 (HeckeWeil.Money.NormLemma.ti1' q5)
                               have q25 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (q4 ^ 4 :)) q24
                               have q26 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q25 (HeckeWeil.Money.NormLemma.rr q3)
                               have q27 := HeckeWeil.Money.NormLemma.tr _ _ _ q26 (HeckeWeil.Money.NormLemma.ticomm q5 q3)
                               have q28 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q27 (HeckeWeil.Money.NormLemma.qp_nat 1)
                               have q29 := HeckeWeil.Money.NormLemma.tr _ _ _ q28 (HeckeWeil.Money.NormLemma.rpnat q6 1)
                               have q30 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (OfNat.ofNat (nat_lit 1) / q4 ^ OfNat.ofNat (nat_lit 4) * q3) (Nat.cast (OfNat.ofNat (nat_lit 2))) :) _ (HeckeWeil.Money.Translate.rpowN
                                 (normerV u) 2) q29
                               have q31 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q30 (HeckeWeil.Money.NormLemma.rr (ParamV.g u))
                               have q32 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q31
                               have q39 := fun (q34 : q14 < 0) (q35 : 0 ≤ q7) => have q38 := (fun (q36 : 0 ≤ ParamV.g u) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q35 q36) q34 :); (HeckeWeil.Money.refuteLe _ _ q38 :)
                               have q42 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (√(ParamV.g u))) (Real.sqrt_nonneg (ParamV.g u))
                               have q43 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (q4 ^ 4 :)) (HeckeWeil.Money.DB.evenNN q4 2)
                               have q48 := fun (q1 : (¬0 ≤ normerV u ^ 2 * ParamV.g u :)) => have q33 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q32 q1) :); have q40 := (HeckeWeil.Money.protectCut _ q39 q33
                                 (HeckeWeil.Money.DB.evenNN q6 1) :); have q41 := (HeckeWeil.Money.protectCut _ q19 q33 (HeckeWeil.Money.relax _ _ q40) :); have q44 := (HeckeWeil.Money.protectCut _ q12 q41
                                 (HeckeWeil.Money.DB.mulNN _ _ q42 q43) :); have q45 := (HeckeWeil.Money.DB.sqrtB _ (HeckeWeil.Money.relax _ _ q40) :); have q46 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame
                                 (√(ParamV.g u))) q45 :); (HeckeWeil.Money.badPair _ _ q44 (HeckeWeil.Money.DB.mulBN _ _ q46 q43) :)
                               exact Classical.byContradiction q48))]
  unfold cutoff
  (set_option backward.isDefEq.respectTransparency false in
   let q3 := (√(ParamV.g u))⁻¹
   let q4 : ℝ := Nat.cast u.Y
   let q5 := q4 ^ 4
   let q6 := q5⁻¹
   let q7 := q3 * q6
   let q8 := q7 ^ 2
   have q13 := fun (q2 : 0 < q8) (q9 : 0 ≤ q7) => have q12 := (fun (q10 : q7 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 1 q9 q10) q2 :); (HeckeWeil.Money.refuteLe _ _ q12 :)
   let q15 := q8 * ParamV.g u
   have q20 := fun (q14 : q15 < 0) (q16 : ParamV.g u ≤ 0) => have q19 := (fun (q17 : q8 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBB _ _ q17 q16) q14 :); (HeckeWeil.Money.refuteLe _ _ q19 :)
   let q22 := q15 ^ 4
   have q27 := fun (q21 : 0 < q22) (q23 : q15 ≤ 0) => have q26 := (fun (q24 : 0 ≤ q15) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 3 q24 q23) q21 :); (HeckeWeil.Money.refuteLe _ _ q26 :)
   let q29 := HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 * q22
   have q31 := HeckeWeil.Money.DB.scaleSame 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 q22
   have q34 := fun (q28 : 0 < q29) => have q33 := (fun (q30 : q22 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.Same.np q31 q30) q28 :); (HeckeWeil.Money.refuteLe _ _ q33 :)
   let q35 := q4 ^ 15
   let q36 := q35⁻¹
   have q37 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q38 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
   have q39 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
   have q40 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
   have q41 := HeckeWeil.Money.NormLemma.tr _ _ _ q38 (HeckeWeil.Money.NormLemma.tr _ _ _ q39 q40)
   have q42 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q41
   have q43 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q42
   have q44 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999 0)
   have q45 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 6) (HeckeWeil.Money.NormLemma.tr _ _ _ q43 q44)
   have q46 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.qp_nat 3)
   have q47 := HeckeWeil.Money.NormLemma.tr _ _ _ q46 (HeckeWeil.Money.NormLemma.rpnat q4 3)
   have q48 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q4 4) q47
   have q49 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q48)
   have q50 := HeckeWeil.Money.NormLemma.tr _ _ _ q49 (HeckeWeil.Money.NormLemma.ti1' q6)
   have q51 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (q4 ^ 4 :)) q50
   have q52 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q51 (HeckeWeil.Money.NormLemma.rr q3)
   have q53 := HeckeWeil.Money.NormLemma.tr _ _ _ q52 (HeckeWeil.Money.NormLemma.ticomm q6 q3)
   have q54 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q53 (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q55 := HeckeWeil.Money.NormLemma.tr _ _ _ q54 (HeckeWeil.Money.NormLemma.rpnat q7 1)
   have q56 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (OfNat.ofNat (nat_lit 1) / q4 ^ OfNat.ofNat (nat_lit 4) * q3) (Nat.cast (OfNat.ofNat (nat_lit 2))) :) _ (HeckeWeil.Money.Translate.rpowN (normerV u) 2) q55
   have q57 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q56 (HeckeWeil.Money.NormLemma.rr (ParamV.g u))
   have q58 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q57 (HeckeWeil.Money.NormLemma.qp_nat 3)
   have q59 := HeckeWeil.Money.NormLemma.tr _ _ _ q58 (HeckeWeil.Money.NormLemma.rpnat q15 3)
   have q60 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) q59
   have q61 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q45 q60
   have q62 := HeckeWeil.Money.Translate.rpowN (OfScientific.ofScientific 1 false 90) 6
   have q63 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 90) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 89)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 89)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 90 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q64 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q63
   have q65 := HeckeWeil.Money.NormLemma.tr _ _ _ q64 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q66 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 90) q65
   have q67 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q66 (HeckeWeil.Money.NormLemma.qp_nat 5)
   have q68 := HeckeWeil.Money.NormLemma.tr _ _ _ q67 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 5)
     (@HeckeWeil.Money.NormLemma.qp_pow 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 6 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl))
   have q69 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q62 q68)
   have q70 := HeckeWeil.Money.NormLemma.qp_inv 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q71 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q61 (HeckeWeil.Money.NormLemma.tr _ _ _ q69 q70)
   have q72 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q22 _)) (@HeckeWeil.Money.NormLemma.tr _ _ q29
     (@HeckeWeil.Money.NormLemma.tiass' _ _ q22) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q22 q22
     (@HeckeWeil.Money.NormLemma.qp_mul 999999 0 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 rfl)
     (@HeckeWeil.Money.NormLemma.rr q22)))
   have q73 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q22 _) q72
   have q74 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) (HeckeWeil.Money.NormLemma.tr _ _ _ q71 q73)
   have q75 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.qp_nat 14)
   have q76 := HeckeWeil.Money.NormLemma.tr _ _ _ q75 (HeckeWeil.Money.NormLemma.rpnat q4 14)
   have q77 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q4 15) q76
   have q78 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q77)
   have q79 := HeckeWeil.Money.NormLemma.tr _ _ _ q78 (HeckeWeil.Money.NormLemma.ti1' q36)
   have q80 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (q4 ^ 15 :)) q79
   have q81 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q80 (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q82 := HeckeWeil.Money.NormLemma.tr _ _ _ q81 (HeckeWeil.Money.NormLemma.rpnat q36 1)
   have q83 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (OfNat.ofNat (nat_lit 1) / q4 ^ OfNat.ofNat (nat_lit 15)) (Nat.cast (OfNat.ofNat (nat_lit 2))) :) _ (HeckeWeil.Money.Translate.rpowN (tailV u) 2) q82
   let q87 := Real.log (q36 ^ 2)
   let q88 := Real.log q29
   let q91 := Real.log q22
   let q93 := Real.log q4
   let q108 := Real.log q15
   let q110 := Real.log q8
   let q111 := Real.log q7
   let q114 := Real.log q6
   let q115 := Real.log q5
   let q118 := Real.log q3
   let q119 := Real.log √(ParamV.g u)
   let q121 := Real.log q36
   let q123 := Real.log q35
   have q126 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1310720000 q93) _ (HeckeWeil.Money.payLeaf 0 81920000 q123)
   have q127 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 696320000 (Real.log 1)) _ q126
   have q128 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q127
   let q129 := HeckeWeil.Money.scale 81920000 q121
   let q130 := q129 + (HeckeWeil.Money.scale 40960000 q87 + HeckeWeil.Money.scale 327680000 q119)
   let q131 := HeckeWeil.Money.scale 327680000 q115 + HeckeWeil.Money.scale 327680000 q114
   let q132 := HeckeWeil.Money.scale 163840000 (Real.log (ParamV.g u)) + HeckeWeil.Money.scale 327680000 q118 + q131
   let q133 := q130 + q132
   let q134 := HeckeWeil.Money.scale 327680000 q111
   let q135 := HeckeWeil.Money.scale 163840000 q108
   let q136 := HeckeWeil.Money.scale 163840000 q110 + q135
   let q137 := HeckeWeil.Money.scale 40960000 q91
   let q138 := HeckeWeil.Money.scale 40960000 q88
   let q139 := q137 + q138 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 81920000
     (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q140 := q134 + q136 + q139 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))
   have q141 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payLeft _ _ _ q133 _ q128)
   have q142 := HeckeWeil.Money.payLeaf 1310720000 1228800000 q93
   have q143 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q123) _ q142
   have q144 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 696320000 (Real.log 1)) _ q143
   have q145 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q144
   have q146 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payLeft _ _ _ q133 _ q145)
   have q147 := HeckeWeil.Money.payScale 81920000 15 (HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 696320000 (Real.log 1) + (HeckeWeil.Money.scale 0 q123 + HeckeWeil.Money.scale 1310720000 q93)) + q133 + q140)
     (HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 696320000 (Real.log 1) + (HeckeWeil.Money.scale 0 q123 + HeckeWeil.Money.scale 2539520000 q93)) + q133 + q140) q93 q146
   have q149 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2539520000 q93) _ (HeckeWeil.Money.payLeaf 0 81920000 q123)
   have q150 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 696320000 (Real.log 1)) _ q149
   have q151 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q150
   have q152 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payLeft _ _ _ q133 _ q151)
   let q153 := HeckeWeil.Money.scale 81920000 q123
   let q154 := HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 696320000 (Real.log 1) + (q153 + HeckeWeil.Money.scale 2539520000 q93))
   have q155 := HeckeWeil.Money.payRight _ _ _ q154 _ (@HeckeWeil.Money.payLeft 81920000 q130 _ q132 q121 (@HeckeWeil.Money.payLeft 81920000 q129 _ _ q121 (@HeckeWeil.Money.payLeaf 81920000 81920000 q121)))
   have q157 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 327680000 q119) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q87)
   have q158 := HeckeWeil.Money.payLeft _ _ _ q132 _ (HeckeWeil.Money.payRight _ _ _ q129 _ q157)
   have q159 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payRight _ _ _ q154 _ q158)
   let q162 := HeckeWeil.Money.scale 81920000 q87
   let q163 := q129 + (q162 + HeckeWeil.Money.scale 327680000 q119)
   have q164 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (ParamV.g u))) _ (HeckeWeil.Money.payLeaf 0 327680000 q118)
   have q165 := HeckeWeil.Money.payRight _ _ _ q163 _ (HeckeWeil.Money.payLeft _ _ _ q131 _ q164)
   have q166 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payRight _ _ _ q154 _ q165)
   let q167 := HeckeWeil.Money.scale 163840000 (Real.log (ParamV.g u)) + HeckeWeil.Money.scale 0 q118
   let q168 := q167 + q131
   have q169 := HeckeWeil.Money.payLeft _ _ _ q168 _ (@HeckeWeil.Money.payRight 327680000 _ _ q129 q119 (@HeckeWeil.Money.payRight 327680000 _ _ q162 q119 (@HeckeWeil.Money.payLeaf 0 327680000 q119)))
   have q170 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payRight _ _ _ q154 _ q169)
   have q172 := HeckeWeil.Money.payLeaf 1228800000 1310720000 q93
   have q173 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 696320000 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q153 _ q172)
   have q174 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q173
   let q175 := q129 + (q162 + HeckeWeil.Money.scale 0 q119)
   let q176 := q175 + q168
   have q177 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payLeft _ _ _ q176 _ q174)
   let q178 := q153 + HeckeWeil.Money.scale 1228800000 q93
   let q179 := HeckeWeil.Money.scale 696320000 (Real.log 1) + q178
   let q180 := HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q179
   have q181 := HeckeWeil.Money.payScale 327680000 4 (q180 + q176 + q140) (q154 + q176 + q140) q93 q177
   have q182 := HeckeWeil.Money.payRight _ _ _ q175 _ (@HeckeWeil.Money.payRight 327680000 q131 _ q167 q115 (@HeckeWeil.Money.payLeft 327680000 _ _ _ q115 (@HeckeWeil.Money.payLeaf 327680000 327680000 q115)))
   have q183 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payRight _ _ _ q180 _ q182)
   have q185 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 655360000 q115) _ (HeckeWeil.Money.payLeaf 0 327680000 q114)
   have q186 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q167 _ q185)
   have q187 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payRight _ _ _ q180 _ q186)
   have q188 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q114) _ (HeckeWeil.Money.payLeaf 327680000 327680000 q115)
   have q189 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q167 _ q188)
   have q190 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payRight _ _ _ q180 _ q189)
   have q193 := HeckeWeil.Money.payLeft _ _ _ q139 _ (@HeckeWeil.Money.payRight 163840000 _ q136 q134 q110 (@HeckeWeil.Money.payLeft 163840000 _ _ q135 q110 (@HeckeWeil.Money.payLeaf 0 163840000 q110)))
   have q194 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))) _ q193
   let q195 := q167 + (HeckeWeil.Money.scale 327680000 q115 + HeckeWeil.Money.scale 0 q114)
   let q196 := q175 + q195
   let q197 := q180 + q196
   let q198 := HeckeWeil.Money.scale 0 q110
   let q199 := q198 + q135
   have q200 := HeckeWeil.Money.payLeft _ _ _ q199 _ (HeckeWeil.Money.payLeaf 327680000 327680000 q111)
   have q201 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q139 _ q200)
   let q202 := HeckeWeil.Money.scale 655360000 q111
   let q203 := q202 + q199
   have q204 := HeckeWeil.Money.payScale 163840000 2 (q197 + (q134 + q199 + q139 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (q197 + (q203 + q139 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) q111 (HeckeWeil.Money.payRight _ _ _ q197 _ q201)
   have q206 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 81920000
     (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (@HeckeWeil.Money.payLeft 40960000 _ q137 q138 q91
     (@HeckeWeil.Money.payLeaf 0 40960000 q91))
   have q207 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))) _ (HeckeWeil.Money.payRight _ _ _ q203 _ q206)
   let q208 := HeckeWeil.Money.scale 0 q91 + q138
   let q209 := q208 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 81920000
     (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   have q210 := HeckeWeil.Money.payLeft _ _ _ q209 _ (@HeckeWeil.Money.payRight 163840000 q199 _ q202 q108 (@HeckeWeil.Money.payRight 163840000 q135 _ q198 q108 (@HeckeWeil.Money.payLeaf 163840000 163840000 q108)))
   have q211 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))) _ q210
   let q212 := q202 + (q198 + HeckeWeil.Money.scale 327680000 q108)
   let q213 := q212 + q209 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))
   let q214 := q197 + q213
   have q215 := HeckeWeil.Money.payScale 40960000 4 (q197 + (q203 + q209 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) q214 q108 (HeckeWeil.Money.payRight _ _ _ q197 _ q211)
   have q217 := HeckeWeil.Money.payLeaf 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q218 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q217
   have q219 := HeckeWeil.Money.payLeft _ _ _ q196 _ (HeckeWeil.Money.payLeft _ _ _ q179 _ q218)
   let q220 := HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q179 + q196
   let q221 := q220 + q213
   have q222 := HeckeWeil.Money.payScale 81920000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q221 q214 1 (HeckeWeil.Money.payLeft _ _ _ q213 _ q219)
   have q223 := HeckeWeil.Money.payLeaf 81920000 81920000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q224 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q223
   have q225 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1) _ q224
   have q226 := HeckeWeil.Money.payLeft _ _ _ q196 _ (HeckeWeil.Money.payLeft _ _ _ q179 _ q225)
   have q227 := HeckeWeil.Money.payScale 81920000 1 q221 (HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 163840000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q179 + q196 + q213) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (HeckeWeil.Money.payLeft _ _ _ q213 _ q226)
   have q230 := HeckeWeil.Money.payLeaf 81920000 81920000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))) _ q230
   have q232 := HeckeWeil.Money.payRight _ _ _ q212 _ (HeckeWeil.Money.payRight _ _ _ q208 _ q231)
   have q233 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))) _ q232
   have q235 := HeckeWeil.Money.payLeaf 696320000 655360000 (Real.log 1)
   have q236 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q178 _ q235)
   have q237 := HeckeWeil.Money.payLeft _ _ _ (q212 + (q208 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 163840000
     (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ q196 _ q236)
   have q239 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999))
   have q240 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 163840000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q239
   have q241 := HeckeWeil.Money.payRight _ _ _ q212 _ (HeckeWeil.Money.payRight _ _ _ q208 _ q240)
   have q242 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))) _ q241
   let q243 := HeckeWeil.Money.scale 1351680000 (Real.log 1) + q178
   let q244 := HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q243 + q196
   have q245 := HeckeWeil.Money.payLeaf 1351680000 40960000 (Real.log 1)
   have q246 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q178 _ q245)
   let q247 := q212 + (q208 + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 163840000
     (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
   have q248 := HeckeWeil.Money.payLeft _ _ _ (q247 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ q196 _ q246)
   have q249 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q250 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) _ q249
   have q251 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ q250
   let q252 := HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 1392640000 (Real.log 1) + q178) + q196
   have q253 := HeckeWeil.Money.payRight _ _ _ q252 _ (HeckeWeil.Money.payRight _ _ _ q247 _ q251)
   have q254 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q248 (HeckeWeil.Money.payNeg _ _ _ _ q253)
   have q256 := HeckeWeil.Money.payLeaf 0 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0))
   have q257 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) _ q256
   have q258 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q257
   have q259 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ q258
   have q260 := HeckeWeil.Money.payRight _ _ _ q252 _ (HeckeWeil.Money.payRight _ _ _ q247 _ q259)
   have q261 := HeckeWeil.Money.payScale 40960000 5 (q252 + (q247 + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (q252 + (q247 + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) q260
   have q262 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))
   have q263 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0))) _ q262
   have q264 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q263
   have q265 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ q264
   have q266 := HeckeWeil.Money.payRight _ _ _ q252 _ (HeckeWeil.Money.payRight _ _ _ q247 _ q265)
   have q267 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) _ q249
   have q268 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ q267
   have q269 := HeckeWeil.Money.payRight _ _ _ q252 _ (HeckeWeil.Money.payRight _ _ _ q247 _ q268)
   have q273 := HeckeWeil.Money.payLeaf 40960000 409600000 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0))
   have q274 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0))) _ q273
   have q275 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q274
   have q276 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0)))) _ q275
   have q277 := HeckeWeil.Money.payRight _ _ _ q252 _ (HeckeWeil.Money.payRight _ _ _ q247 _ q276)
   have q278 := HeckeWeil.Money.payScale 204800000 2 (q252 + (q247 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (q252 + (q247 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) q277
   have q279 := HeckeWeil.Money.payLeaf 450560000 204800000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0))
   have q280 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0))) _ q279
   have q281 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q280
   have q282 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0)))) _ q281
   have q283 := HeckeWeil.Money.payRight _ _ _ q252 _ (HeckeWeil.Money.payRight _ _ _ q247 _ q282)
   have q284 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q257
   have q285 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 450560000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ q284
   have q286 := HeckeWeil.Money.payRight _ _ _ q252 _ (HeckeWeil.Money.payRight _ _ _ q247 _ q285)
   have q288 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0))
   have q289 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0))) _ q288
   have q290 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q289
   have q291 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0)))) _ q290
   have q292 := HeckeWeil.Money.payRight _ _ _ q252 _ (HeckeWeil.Money.payRight _ _ _ q247 _ q291)
   have q293 := HeckeWeil.Money.payScale 40960000 1 (q252 + (q247 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (q252 + (q247 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) q292
   have q294 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0))
   have q295 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10936320000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q294
   have q296 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 450560000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0))) _ q295
   have q297 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0)))) _ q296
   have q298 := HeckeWeil.Money.payRight _ _ _ q252 _ (HeckeWeil.Money.payRight _ _ _ q247 _ q297)
   have q299 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q263
   have q300 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 450560000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))) _ q299
   have q301 := HeckeWeil.Money.payRight _ _ _ q252 _ (HeckeWeil.Money.payRight _ _ _ q247 _ q300)
   have q303 := HeckeWeil.Money.payLeaf 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503648305080000 21872640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q304 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q303
   have q305 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1) _ q304
   have q306 := HeckeWeil.Money.payLeft _ _ _ q196 _ (HeckeWeil.Money.payLeft _ _ _ q243 _ q305)
   let q307 := q247 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))
   let q308 := HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503648305080000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q243 + q196
   have q309 := HeckeWeil.Money.payScale 40960000 534 (q308 + q307) (q244 + q307) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q307 _ q306)
   have q310 := HeckeWeil.Money.payLeft _ _ _ q307 _ (HeckeWeil.Money.payLeft _ _ _ q196 _ q246)
   have q311 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 450560000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0))) _ q295
   have q312 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0)))) _ q311
   have q313 := HeckeWeil.Money.payRight _ _ _ q308 _ (HeckeWeil.Money.payRight _ _ _ q247 _ q312)
   have q316 := HeckeWeil.Money.payLeaf 0 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0))
   have q317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0))) _ q316
   have q318 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10485760000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q317
   have q319 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0)))) _ q318
   have q320 := HeckeWeil.Money.payRight _ _ _ q308 _ (HeckeWeil.Money.payRight _ _ _ q247 _ q319)
   have q321 := HeckeWeil.Money.payScale 450560000 1 (q308 + (q247 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10485760000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (q308 + (q247 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10485760000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) q320
   have q322 := HeckeWeil.Money.payLeaf 10485760000 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q323 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0))) _ q322
   have q324 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 450560000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0))) _ q323
   have q325 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0)))) _ q324
   have q326 := HeckeWeil.Money.payRight _ _ _ q308 _ (HeckeWeil.Money.payRight _ _ _ q247 _ q325)
   have q327 := HeckeWeil.Money.payLeaf 0 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0))
   have q328 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0))) _ q327
   have q329 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10485760000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q328
   have q330 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0)))) _ q329
   have q331 := HeckeWeil.Money.payRight _ _ _ q308 _ (HeckeWeil.Money.payRight _ _ _ q247 _ q330)
   have q333 := HeckeWeil.Money.payLeaf 0 10485760000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q334 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0))) _ q333
   have q335 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0))) _ q334
   have q336 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0)))) _ q335
   let q337 := HeckeWeil.Money.scale 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503648305080000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q179
   let q338 := q337 + q196
   have q339 := HeckeWeil.Money.payRight _ _ _ q338 _ (HeckeWeil.Money.payRight _ _ _ q247 _ q336)
   let q340 := q247 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10485760000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))
   have q341 := HeckeWeil.Money.payScale 655360000 16 (q338 + (q247 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0))))))) (q338 + q340) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q339
   have q342 := HeckeWeil.Money.payLeft _ _ _ q340 _ (@HeckeWeil.Money.payLeft 655360000 q337 _ q196 _ (@HeckeWeil.Money.payRight 655360000 q179 q243 _ _ (HeckeWeil.Money.payLeft _ _ _ q178 _ q235)))
   have q343 := HeckeWeil.Money.payLeaf 0 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0))
   have q344 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0))) _ q343
   have q345 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0))) _ q344
   have q346 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0)))) _ q345
   have q347 := HeckeWeil.Money.payRight _ _ _ q338 _ (HeckeWeil.Money.payRight _ _ _ q247 _ q346)
   have q349 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q91) _ (HeckeWeil.Money.payLeaf 0 40960000 q88)
   have q350 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 163840000
     (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q349
   have q351 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0))))) _ (HeckeWeil.Money.payRight _ _ _ q212 _ q350)
   have q352 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q91 + HeckeWeil.Money.scale 0 q88) _ q240
   have q353 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0))))) _ (HeckeWeil.Money.payRight _ _ _ q212 _ q352)
   have q354 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q88) _ (HeckeWeil.Money.payLeaf 0 40960000 q91)
   have q355 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 163840000
     (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q354
   have q356 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0))))) _ (HeckeWeil.Money.payRight _ _ _ q212 _ q355)
   have q357 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q338 _ q353) (HeckeWeil.Money.payRight _ _ _ q338 _ q356)
   let q359 := q137 + HeckeWeil.Money.scale 0 q88
   let q360 := q359 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 163840000
     (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   have q361 := HeckeWeil.Money.payLeft _ _ _ q360 _ (@HeckeWeil.Money.payRight 163840000 q199 _ q202 q108 (@HeckeWeil.Money.payRight 163840000 q135 _ q198 q108 (@HeckeWeil.Money.payLeaf 163840000 163840000 q108)))
   have q362 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0))))) _ q361
   have q363 := HeckeWeil.Money.payRight _ _ _ q202 _ (@HeckeWeil.Money.payLeft 163840000 q198 _ q135 q110 (@HeckeWeil.Money.payLeaf 0 163840000 q110))
   have q364 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q360 _ q363)
   have q365 := HeckeWeil.Money.payLeaf 163840000 163840000 (Real.log (ParamV.g u))
   have q366 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q118) _ q365
   have q367 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 327680000 q115 + HeckeWeil.Money.scale 0 q114) _ q366
   have q368 := HeckeWeil.Money.payRight _ _ _ q337 _ (HeckeWeil.Money.payRight _ _ _ q175 _ q367)
   let q369 := q202 + q136
   let q370 := q369 + q360
   let q371 := q370 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)))))
   have q372 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q338 _ q364) (HeckeWeil.Money.payLeft _ _ _ q371 _ q368)
   have q375 := HeckeWeil.Money.payLeft _ _ _ q195 _ (@HeckeWeil.Money.payRight 327680000 _ _ q129 q119 (@HeckeWeil.Money.payRight 327680000 _ _ q162 q119 (@HeckeWeil.Money.payLeaf 0 327680000 q119)))
   have q376 := HeckeWeil.Money.payLeft _ _ _ q371 _ (HeckeWeil.Money.payRight _ _ _ q337 _ q375)
   let q377 := q163 + q195
   let q378 := q337 + q377 + q371
   have q379 := HeckeWeil.Money.payScale 163840000 2 (q338 + q371) q378 q119 q376
   have q385 := fun (q380 : 0 < q15) (q381 : 0 ≤ q8) => have q384 := (fun (q382 : ParamV.g u ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q381 q382) q380 :); (HeckeWeil.Money.refuteLe _ _ q384 :)
   have q389 := HeckeWeil.Money.payLeaf 0 5677875200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1
   have q390 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503648305080000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q389
   have q391 := HeckeWeil.Money.payLeft _ _ _ q377 _ (HeckeWeil.Money.payLeft _ _ _ q179 _ q390)
   let q392 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503648305080000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q179 + q377 + q371
   have q393 := HeckeWeil.Money.payScale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050367017772 6931 q392 q378 1 (HeckeWeil.Money.payLeft _ _ _ q371 _ q391)
   have q394 := HeckeWeil.Money.payLeaf 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503648305080000 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q395 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q394
   have q396 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q395
   have q397 := HeckeWeil.Money.payLeft _ _ _ q377 _ (HeckeWeil.Money.payLeft _ _ _ q179 _ q396)
   let q398 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001007318482800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q179 + q377 + q371
   have q399 := HeckeWeil.Money.payScale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050367017772 10000 q392 q398 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q371 _ q397)
   have q400 := HeckeWeil.Money.payLeaf 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503720963790000 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503597519010000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q401 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q400
   have q402 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q401
   have q403 := HeckeWeil.Money.payLeft _ _ _ q377 _ (HeckeWeil.Money.payLeft _ _ _ q179 _ q402)
   let q404 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503720963790000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q179 + q377 + q371
   have q405 := HeckeWeil.Money.payScale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050359751901 10000 q404 q398 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q371 _ q403)
   have q406 := HeckeWeil.Money.payLeaf 0 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1
   have q407 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503720963790000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q406
   have q408 := HeckeWeil.Money.payLeft _ _ _ q377 _ (HeckeWeil.Money.payLeft _ _ _ q179 _ q407)
   let q409 := HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503720963790000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q179 + q377 + q371
   have q410 := HeckeWeil.Money.payScale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050359751901 6932 q404 q409 1 (HeckeWeil.Money.payLeft _ _ _ q371 _ q408)
   have q412 := HeckeWeil.Money.payLeaf 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000 50786070000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q413 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q412
   have q414 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1) _ q413
   have q415 := HeckeWeil.Money.payLeft _ _ _ q377 _ (HeckeWeil.Money.payLeft _ _ _ q179 _ q414)
   let q416 := q180 + q377
   let q417 := q416 + q371
   have q418 := HeckeWeil.Money.payScale 2670000 19021 q417 q409 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q371 _ q415)
   have q419 := HeckeWeil.Money.payLeaf 0 10936320000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q420 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0))) _ q419
   have q421 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 450560000 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0))) _ q420
   have q422 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0)))) _ q421
   have q423 := HeckeWeil.Money.payRight _ _ _ q416 _ (HeckeWeil.Money.payRight _ _ _ q370 _ q422)
   have q424 := HeckeWeil.Money.payScale 2670000 4096 q417 (q416 + (q370 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q423
   have q425 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))) _ (@HeckeWeil.Money.payRight 81920000 _ q360 q369 _ (@HeckeWeil.Money.payRight 81920000 _ _ q359 _ q231))
   have q426 := HeckeWeil.Money.payRight _ _ _ q153 _ (HeckeWeil.Money.payLeaf 1228800000 81920000 q93)
   have q427 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 696320000 (Real.log 1)) _ q426
   have q428 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q427
   let q429 := q369 + (q359 + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)) + HeckeWeil.Money.scale 81920000
     (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)))))
   have q430 := HeckeWeil.Money.payLeft _ _ _ q429 _ (HeckeWeil.Money.payLeft _ _ _ q377 _ q428)
   have q433 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))) _ (@HeckeWeil.Money.payRight 40960000 _ q139 q369 q88 (@HeckeWeil.Money.payLeft 40960000 q359 _ _ q88 (@HeckeWeil.Money.payRight 40960000 _ q138 q137 q88
     (HeckeWeil.Money.payLeaf 0 40960000 q88))))
   let q434 := HeckeWeil.Money.scale 5678694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349093800177732 1 + (HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503670177720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 696320000 (Real.log 1) + (q153 + HeckeWeil.Money.scale 1310720000 q93))
   let q435 := q434 + (q130 + q195)
   have q437 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (HeckeWeil.Money.scale 204800000
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 450560000
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + HeckeWeil.Money.scale 655360000 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) + HeckeWeil.Money.scale 10936320000
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))))) _ (@HeckeWeil.Money.payLeft 327680000 _ q369 q139 q111 (@HeckeWeil.Money.payLeft 327680000 q134 q202 q136 q111 (HeckeWeil.Money.payLeaf 327680000 327680000 q111)))
   have q438 := HeckeWeil.Money.payLeft _ _ _ q140 _ (@HeckeWeil.Money.payRight 327680000 _ _ q434 q118 (@HeckeWeil.Money.payRight 327680000 q195 _ q130 q118 (@HeckeWeil.Money.payLeft 327680000 q167 _ _ q118 q164)))
   have q439 := HeckeWeil.Money.payRight _ _ _ q434 _ (@HeckeWeil.Money.payRight 327680000 _ q132 q130 q114 (@HeckeWeil.Money.payRight 327680000 _ q131 _ q114 (@HeckeWeil.Money.payRight 327680000 _ _ _ q114
     (HeckeWeil.Money.payLeaf 0 327680000 q114))))
   have q440 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q438 (HeckeWeil.Money.payLeft _ _ _ q140 _ q439)
   have q446 := fun (q441 : 0 < q15) (q442 : 0 ≤ ParamV.g u) => have q445 := (fun (q443 : q8 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q443 q442) q441 :); (HeckeWeil.Money.refuteLe _ _ q445 :)
   have q455 := fun (q86 : q87 < q88) (q89 : 0 ≤ q7) (q90 : q88 = Real.log
     (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) + q91)
     (q92 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q93) (q94 : HeckeWeil.Money.scale 19021 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (q95 : Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0) = HeckeWeil.Money.scale 16 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (q96 : Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) + Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) (q97 : Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0) = HeckeWeil.Money.scale 534 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q98 : Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0) = HeckeWeil.Money.scale 1
     (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + Real.log
     (HeckeWeil.Money.NormLemma.qp 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 0)) (q99 : Real.log
     (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 582076609134674072265624 0)) + Real.log
     (HeckeWeil.Money.NormLemma.qp 23283064365386962890624 0)) (q100 : Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 5
     (Real.log (HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + Real.log
     (HeckeWeil.Money.NormLemma.qp 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 0))
     (q101 : Real.log (HeckeWeil.Money.NormLemma.qp 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) = Real.log 1 + -Real.log
     (HeckeWeil.Money.NormLemma.qp 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     (q102 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q103 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q104 : Real.log 1 = 0) (q105 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q106 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q107 : q91 = HeckeWeil.Money.scale 4 q108) (q109 : q110 = HeckeWeil.Money.scale 2 q111) (q112 : 0 ≤ q8) (q113 : q114 = -q115) (q116 : q115 = HeckeWeil.Money.scale 4 q93) (q117 : q118 = -q119)
     (q120 : q87 = HeckeWeil.Money.scale 2 q121) (q122 : q121 = -q123) (q124 : q123 = HeckeWeil.Money.scale 15 q93) => have q148 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q141 q147 (HeckeWeil.Money.weakenEq _ _ q124) :);
     have q156 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q152) (HeckeWeil.Money.payLeft _ _ _ q140 _ q155) (HeckeWeil.Money.flipEq _ _ q122) :); have q160 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 40960000 2 _ _ q121 (HeckeWeil.Money.payLeft _ _ _ q140 _ q155)) q159 (@HeckeWeil.Money.flipEq q87 _ q120) :); have q161 := (HeckeWeil.Money.stepLL _ _ _ q148 (HeckeWeil.Money.stepLL _ _ _ q156 q160) :);
     have q171 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q166 (HeckeWeil.Money.payNeg _ _ _ _ q170) (HeckeWeil.Money.weakenEq _ _ q117) :); have q184 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q181 q183 (HeckeWeil.Money.flipEq _ _ q116) :);
     have q191 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q187 (HeckeWeil.Money.payNeg _ _ _ _ q190) (HeckeWeil.Money.weakenEq _ _ q113) :); have q192 := (HeckeWeil.Money.stepLL _ _ _ q171 (HeckeWeil.Money.stepLL _ _ _ q184 q191) :);
     have q205 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q197 _ q194) q204 (@HeckeWeil.Money.weakenEq q110 _ q109) :); have q216 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q197 _ q207) q215 (@HeckeWeil.Money.weakenEq q91 _ q107) :); have q228 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q222 q227 (@HeckeWeil.Money.flipEq _ _ q106) :);
     have q229 := (HeckeWeil.Money.stepLL _ _ _ q205 (HeckeWeil.Money.stepLL _ _ _ q216 q228) :); have q234 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q213 _ q226) (HeckeWeil.Money.payRight _ _ _ q220 _ q233)
     (@HeckeWeil.Money.flipEq _ _ q105) :); have q238 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 655360000 _) q237 (HeckeWeil.Money.flipEq _ _ q104) :); have q255 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q244 _ q242) q254 (@HeckeWeil.Money.weakenEq _ _ q101) :); have q270 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q261 q266) q269 (@HeckeWeil.Money.flipEq _ _ q100) :);
     have q271 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q234 q238) (HeckeWeil.Money.stepLL _ _ _ q255 q270) :); have q272 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q161 q192)
     (HeckeWeil.Money.stepLL _ _ _ q229 q271) :); have q287 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q278 q283) q286 (@HeckeWeil.Money.flipEq _ _ q99) :); have q302 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q293 q298) q301 (@HeckeWeil.Money.flipEq _ _ q98) :); have q314 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q309 q310) q313 (@HeckeWeil.Money.flipEq _ _ q97) :);
     have q315 := (HeckeWeil.Money.stepLL _ _ _ q287 (HeckeWeil.Money.stepLL _ _ _ q302 q314) :); have q332 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q321 q326) q331 (@HeckeWeil.Money.flipEq _ _ q96) :);
     have q348 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q341 q342) q347 (@HeckeWeil.Money.flipEq _ _ q95) :); have q358 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q338 _ q351) q357 (@HeckeWeil.Money.weakenEq q88 _ q90) :); have q411 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q393 q399 q103)
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q405 q410 q102) :); have q431 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q416 _ q425) q430 q92 :); have q432 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q418 q424 q94) q431 :); have q436 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 40960000 _ _ q429 q87 (@HeckeWeil.Money.payRight 40960000 _ q377 _ q87
     (@HeckeWeil.Money.payLeft 40960000 q130 q163 q195 q87 (HeckeWeil.Money.payRight _ _ _ q129 _ q157)))) (HeckeWeil.Money.payRight _ _ _ q435 _ q433) q86 :); have q454 := (fun (q125 : 0 < q15) =>
     have q373 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q338 _ q362) q372 (@HeckeWeil.Money.weakenEq q108 _ (@HeckeWeil.Money.DB.mulLogP q8 _ q125)) :); have q374 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q332 q348) (HeckeWeil.Money.stepLL _ _ _ q358 q373) :); have q386 := (HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ q385 q125 q112) :); have q387 := (HeckeWeil.Money.flipEq _ _
     (HeckeWeil.Money.DB.sqrtLog _ q386) :); have q388 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q371 _ q368) q379 q387 :); have q447 := (HeckeWeil.Money.protectCut _ q13
     (HeckeWeil.Money.protectCut _ q446 q125 q386) q89 :); have q448 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q447) :); have q449 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q435 _ q437) q440 q448 :); have q450 := (HeckeWeil.Money.stepLT _ _ _ q432 (HeckeWeil.Money.stepTL _ _ _ q436 q449) :); have q451 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepLT _ _ _ q388 q411) q450 :); have q452 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q315 q374) q451 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q272 q452) :) :);
     (HeckeWeil.Money.refuteLt _ _ q454 :)
   have q456 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q457 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q456
   have q458 := HeckeWeil.Money.NormLemma.tr _ _ _ q457 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q459 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q458
   have q460 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q459) (HeckeWeil.Money.NormLemma.rr q4)
   have q461 := HeckeWeil.Money.Translate.yes _ _ q460 (ParamV.y_big u)
   have q462 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q461
   have q463 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame q4 7) q462
   have q464 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q35) q463
   have q466 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (√(ParamV.g u))) (Real.sqrt_nonneg (ParamV.g u))
   have q467 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q5) (HeckeWeil.Money.DB.evenNN q4 2)
   have q468 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q469 := HeckeWeil.Money.LogConst.splitLog 23283064365386962890624 24 16 0 rfl
   have q470 := HeckeWeil.Money.LogConst.splitLog 582076609134674072265624 23283064365386962890624 1 24 rfl
   have q471 := HeckeWeil.Money.LogConst.splitLog 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 1 534 0 rfl
   have q472 := HeckeWeil.Money.LogConst.splitLog 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 582076609134674072265624 1 56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189183 rfl
   have q473 := HeckeWeil.Money.LogConst.splitLog 7888609052210118054117285652827862296732064351090230047702789306640624 582076609134674072265624 2 23283064365386962890624 rfl
   have q474 := HeckeWeil.Money.LogConst.splitLog 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 7888609052210118054117285652827862296732064351090230047702789306640624 5 32733906078961418700131896968275991522166420460430647894832913680961337964046745548832700923259041571508866841275600710092172565458853930533285275893759999999999999999999999999999999999 rfl
   have q475 := HeckeWeil.Money.LogConst.ratLog 0 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999
   have q476 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q484 := fun (q479 : q15 < 0) (q480 : 0 ≤ q8) => have q483 := (fun (q481 : 0 ≤ ParamV.g u) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q480 q481) q479 :); (HeckeWeil.Money.refuteLe _ _ q483 :)
   have q491 := fun (q1 : (¬OfScientific.ofScientific 1 false 6 * (normerV u ^ 2 * ParamV.g u) ^ 4 / OfScientific.ofScientific 1 false 90 ^ 6 ≤ tailV u ^ 2 :)) => have q84 := (HeckeWeil.Money.Translate.no _ _
     (HeckeWeil.Money.Translate.r_le _ _ _ _ q74 q83) q1 :); have q85 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.DB.evenNN q36 1) (HeckeWeil.Money.refuteLe _ _ q84) :); have q465 := (HeckeWeil.Money.DB.logPosLt _ _
     (HeckeWeil.Money.DB.evenPos _ 2 q464) (HeckeWeil.Money.refuteLe _ _ q84) :); have q477 := (HeckeWeil.Money.protectCut _ q455 q465 (HeckeWeil.Money.DB.mulNN _ _ q466 q467) (@HeckeWeil.Money.DB.mulLogP _ q22 q85)
     (@HeckeWeil.Money.DB.logPosLe _ q4 (@Real.exp_pos _) q461) q468 q469 q470 q471 q472 q473 q474 q475 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q476 (HeckeWeil.Money.DB.powLog q15 4)
     (HeckeWeil.Money.DB.powLog q7 2) (HeckeWeil.Money.DB.evenNN q7 1) (Real.log_inv q5) (HeckeWeil.Money.DB.powLog q4 4) (Real.log_inv (√(ParamV.g u))) (HeckeWeil.Money.DB.powLog q36 2) (Real.log_inv q35)
     (HeckeWeil.Money.DB.powLog q4 15) :); have q478 := (HeckeWeil.Money.protectCut _ q27 (HeckeWeil.Money.protectCut _ q34 q85) q477 :); have q485 := (HeckeWeil.Money.protectCut _ q484 q478 (HeckeWeil.Money.DB.evenNN q7 1) :);
     have q486 := (HeckeWeil.Money.protectCut _ q20 q478 (HeckeWeil.Money.relax _ _ q485) :); have q487 := (HeckeWeil.Money.protectCut _ q13 q486 (HeckeWeil.Money.DB.mulNN _ _ q466 q467) :); have q488 := (HeckeWeil.Money.DB.sqrtB _
     (HeckeWeil.Money.relax _ _ q485) :); have q489 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame (√(ParamV.g u))) q488 :); (HeckeWeil.Money.badPair _ _ q487 (HeckeWeil.Money.DB.mulBN _ _ q489 q467) :)
   exact Classical.byContradiction q491)

end Assembly
end OAI.NumberTheory.ShaFiniteness
