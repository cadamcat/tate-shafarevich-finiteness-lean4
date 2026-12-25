-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.MX.Setup
public import OAI.NumberTheory.ShaAV.NN.Basic
public import OAI.NumberTheory.ShaAV.Taylor.Index

/-!
# Template and packet sizes

We choose the explicit sizes as functions of the dynamic data, grid
level, and precision index. A few coarse bounds are included here.
-/

@[expose] public section
noncomputable section

namespace SAV.MX.DynData

open OAI.NumberTheory.ShaFiniteness Filter

variable {X : AV} (A : DynData X)

/-- Template size parameter. -/
@[no_expose] def T (l : ℕ) : ℕ :=
  ⌈if 2 ^ l = A.u.D then A.u.P ^ (200 * Param.A) else A.u.L ^ 100⌉₊

/-- Downstairs degree per unit packet scale (reference target). -/
def rate (l : ℕ) : ℝ :=
  if 2 ^ l = A.u.D then 1 / A.u.P ^ (2000 * Param.A) else 20 * A.u.dim

/-- Multiplicity. -/
@[no_expose] def t (l j : ℕ) : ℕ := ⌊j * A.rate l / A.T l⌋₊

/-- Downstairs degree. -/
def J (l j : ℕ) : ℕ := (A.T l - 1) * A.t l j

/-- Packet threshold parameter. -/
def H (l j : ℕ) : ℕ := (A.T l - 2) * A.t l j

section
variable [NNData]

/-- Maximum packet weight. -/
def N (l j : ℕ) : ℕ := X.e * A.H l j - 1

abbrev idx (l j : ℕ) := Taylor.idx X.wt (A.N l j)

abbrev Slot (l j : ℕ) := A.u.Grid (2^l) × A.idx l j

end

/-- Rank-comparison defect at this template size. -/
def defect (l : ℕ) : ℝ :=
  if 2 ^ l = A.u.D then 1 / A.u.P ^ (190 * Param.A) else 1 / A.u.L ^ 90

set_option maxHeartbeats 4000000 in
lemma level_bound {l : ℕ} (hl : 2^l ∣ A.u.D) : (l : ℝ) ≤ A.u.L ^ (1.01 : ℝ) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := @HPow.hPow ℝ ℝ ℝ _ (ParamV.L A.u) 1.01
   have q3 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q4 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q3
   have q5 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471554129871 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091951426711503 (Real.log 1)) _ q4
   let q6 := A.u.base
   let q7 : ℝ := Nat.cast (Param.r q6)
   let q8 := Real.log q7
   let q9 := Real.log q8
   let q10 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q8
   let q11 := Real.log q10
   let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 7169351680000 q11
   let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 q9 + q12
   let q14 := Real.log (q10 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 100 99)
   let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 7098368000000 q14
   let q16 := q15 + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091880450129871 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q17 := q13 + (OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q16)
   have q18 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q5
   let q19 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast l
   let q20 := Real.log q19
   let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 7098368000000 q20
   let q22 := Real.log (Nat.cast l)
   let q23 := q21 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368000000 q22
   let q24 : ℝ := Nat.cast q6.t
   let q25 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q24
   let q26 := Real.log q25
   let q27 := OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 q26
   let q28 := Real.log q24
   let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 q28
   let q30 := q27 + q29
   let q31 := q23 + q30
   let q32 := ParamV.P A.u
   let q33 := Real.log q32
   let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 7098368000000 (Real.log q33)
   let q35 := Real.log (q10 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1000000 999999)
   let q36 := OAI.NumberTheory.HeckeWeil.Money.scale 7098368000000 q35
   let q37 := q36 + (OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   let q38 := q31 + (q34 + q37)
   have q39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q18
   let q40 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471554129871
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091951426711503
     (Real.log 1)) + q17
   let q41 := q40 + q38
   let q42 := OAI.NumberTheory.HeckeWeil.Money.scale 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471554129871
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091951426711503
     (Real.log 1)) + q17
   have q43 := OAI.NumberTheory.HeckeWeil.Money.payScale 70976581632 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q41 (q42 + q38) 1 q39
   have q44 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 70976581632 70976581632 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q45 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q44
   have q46 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471554129871 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091951426711503 (Real.log 1)) _ q45
   have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q46
   have q48 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q47
   have q49 := OAI.NumberTheory.HeckeWeil.Money.payScale 70976581632 1 q41 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 141953163264
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471554129871
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091951426711503
     (Real.log 1)) + q17 + q38) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q48
   have q50 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q43 q49 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
     (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q51 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70976581632 q34 _ q37 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70976581632 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 70976581632 70976581632 _)))
   have q52 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q40 _ q51
   have q53 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q48 q52 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have q54 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q50 q53
   have q55 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091951426711503 7240321163264 (Real.log 1)
   have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471554129871 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q55
   have q57 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q56
   have q58 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q57
   let q59 := OAI.NumberTheory.HeckeWeil.Money.scale 141953163264 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 7098368000000 (Real.log q33)
   have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q31 + (q59 + q37)) _ q58
   have q61 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ Real.log_one
   have q62 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 7240321163264 _) q60 q61
   have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 70976581632 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q63
   have q65 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q64
   have q66 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q65
   have q67 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q66
   let q68 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471554129871
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099191747874767
     (Real.log 1)) + q17
   have q69 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q68 _ q67
   let q70 := q31 + (q59 + (q36 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q71 := OAI.NumberTheory.HeckeWeil.Money.payScale 70976581632 1 (q68 + q70) (q68 + (q31 + (q59 + (q36 + (OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q69
   have q72 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 70976581632 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
   have q73 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q72
   have q74 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q73
   have q75 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q74
   have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q75
   have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q68 _ q76
   have q78 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q71 q77
   have q79 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 70976581632 70976581632 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q79
   have q81 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q13 _ q80
   have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471554129871
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099191747874767
     (Real.log 1))) _ q81
   have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q70 _ q82
   have q84 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q78 q83 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
   have q85 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q62 q84
   have q86 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q54 q85
   have q87 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329600966607 141953163264 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q88 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135 (Real.log 1)) _ q87
   have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q88
   let q90 := q13 + (OAI.NumberTheory.HeckeWeil.Money.scale 141953163264 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q16)
   have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q90 _ q89
   have q92 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q70 _ q91
   let q93 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329600966607
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135
     (Real.log 1)) + q90
   have q94 := OAI.NumberTheory.HeckeWeil.Money.payScale 70976581632 2 (q93 + q70) (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471554129871
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135
     (Real.log 1)) + q90 + q70) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q92
   have q95 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135 70976581632 (Real.log 1)
   have q96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000471554129871 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q95
   have q97 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q96
   have q98 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q90 _ q97
   have q99 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q70 _ q98
   have q100 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q94 q99
   have q101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q72
   have q102 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q101
   have q103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q102
   have q104 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q103
   have q105 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q93 _ q104
   have q106 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q100 q105 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
   have q107 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091809473548239 70976581632 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q15 _ q107
   have q109 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 141953163264 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q108
   have q110 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q13 _ q109
   have q111 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329600966607
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135
     (Real.log 1))) _ q110
   let q112 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q28
   let q113 := q59 + (q36 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
   have q114 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q23 + (q27 + q112) + q113) _ q111
   have q115 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q113 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 70976581632 _ q30 q23 q28 (@OAI.NumberTheory.HeckeWeil.Money.payRight 70976581632 q112 q29 q27 q28
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 70976581632 q28)))
   have q116 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q93 _ q115
   have q117 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q114 q116
   have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q113 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 70976581632 _ _ q23 q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70976581632 q27 _ q112 q26
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 70976581632 70976581632 q26)))
   let q119 := q15 + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091809473548239 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q120 := OAI.NumberTheory.HeckeWeil.Money.scale 141953163264 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q119
   have q121 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329600966607
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135
     (Real.log 1)) + (q13 + q120)) _ q118
   have q131 := fun (q122 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q123 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q125 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q122 :);
     have q126 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q123 :); have q129 := (fun (q124 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q127 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q126
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _))
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q124) :); have q128 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q125 q127 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q128 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q129 :)
   have q132 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q131 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q133 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
   have q134 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have q135 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q136 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
   have q137 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q136 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q138 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q134 q137
   have q139 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q138 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
   have q140 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q133 q139
   have q141 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q140
   have q142 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q24
   have q143 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q141 q142
   have q144 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q143 (Param.t_big q6)
   have q145 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q144
   have q146 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q132 q145
   have q147 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q146
   have q148 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q117 q121 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q147)
   have q149 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q106 q148
   have q150 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q119 _ q79
   let q151 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q9
   let q152 := q151 + q12
   have q153 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q152 _ q150
   have q154 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329600966607
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135
     (Real.log 1))) _ q153
   let q155 := OAI.NumberTheory.HeckeWeil.Money.scale 141953163264 q26
   let q156 := q155 + q112
   let q157 := q23 + q156
   let q158 := q157 + q113
   have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q158 _ q154
   have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q120 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70976581632 q151 _ q12 q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 70976581632 q9))
   have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight 70976581632 (q152 + q120) (q13 + q120) (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329600966607
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135
     (Real.log 1))) q9 q160
   have q162 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q158 _ q161
   have q163 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q159 q162
   let q164 := OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q119
   have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q164 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 70976581632 q12 _ q151 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 7169351680000 70976581632 q11))
   have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329600966607
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135
     (Real.log 1))) _ q165
   have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q158 _ q166
   have q168 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q8
   have q169 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q25
   let q171 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q24)
   have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q171) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q25)
   have q175 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q8) _ q174
   have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q171
   let q177 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q25
   have q178 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q177 _ q176
   have q179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q8) _ q178
   have q185 := fun (q170 : q171 = q25) (q172 : q171 ≤ q8) => have q180 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q175 q179 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q170) :); have q183 := (fun (q173 : q8 < q25) =>
     have q181 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q171 q8 q179 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q8)) q172)
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q8 q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q8)) q175 q173) :);
     have q182 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q180 q181 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q182 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q183 :)
   have q186 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q24 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q187 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   have q188 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q186 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q187)
   have q189 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q24 q187
   have q190 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q6.t
   have q191 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q190 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q24 q24 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q142))
   have q192 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) q191
   have q193 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q192 (Param.r_eq q6)
   have q194 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q189 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q193)
   have q195 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q185 q188 q194
   have q196 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ q169 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q8) q146 q195
   have q197 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q168 q196
   have q198 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q197
   have q199 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q163 q167 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q198)
   have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329600966607
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135 (Real.log 1))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7169351680000 _ _ q164 q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 7169351680000 _ _ q151 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 70976581632 7169351680000 q11)))
   have q201 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q158 _ q200
   let q202 := q151 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 q11
   let q203 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329600966607
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135
     (Real.log 1)) + (q202 + q164) + q158
   have q204 := OAI.NumberTheory.HeckeWeil.Money.payScale 70983680000 101 q203 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329600966607
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135
     (Real.log 1)) + (q151 + OAI.NumberTheory.HeckeWeil.Money.scale 7240328261632 q11 + q164) + q158) q11 q201
   have q205 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 7098368000000 7098368000000 q14
   have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091809473548239 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q205
   have q207 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q206
   have q208 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q202 _ q207
   have q209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329600966607
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135
     (Real.log 1))) _ q208
   have q210 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q158 _ q209
   let q211 := OAI.NumberTheory.HeckeWeil.Money.scale 14196736000000 q14
   let q212 := OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + (q211 + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091809473548239 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   let q213 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329600966607
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135
     (Real.log 1)) + (q202 + q212)
   let q214 := q213 + q158
   have q215 := OAI.NumberTheory.HeckeWeil.Money.payScale 70983680000 100 q203 q214 q14 q210
   have q216 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn q168 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q196)
   have q217 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 100 99 q216
   have q218 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q204 q215 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q217)
   have q219 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 7098368000000 q35
   have q220 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q219
   have q221 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q220
   have q222 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q157 _ q221
   have q223 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q213 _ q222
   let q224 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q35
   let q225 := q59 + (q224 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
   let q226 := q157 + q225
   let q227 := q213 + q226
   have q228 := OAI.NumberTheory.HeckeWeil.Money.payScale 7098368 1000000 q227 q214 q35 q223
   have q229 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q212 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 7098375098368 _ q12 q151 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 70976581632 7098375098368 q11))
   have q230 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329600966607
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135
     (Real.log 1))) _ q229
   have q231 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q226 _ q230
   let q232 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329600966607
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135
     (Real.log 1)) + (q152 + q212)
   have q233 := OAI.NumberTheory.HeckeWeil.Money.payScale 7098368 1000001 q227 (q232 + q226) q11 q231
   have q234 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q228 q233 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.rpQ q10 1000000 999999 q216))
   have q235 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q218 q234
   have q236 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q199 q235
   have q237 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q149 q236
   have q238 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q86 q237
   have q239 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999084711105548239 7098368000000 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q240 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q211 _ q239
   have q241 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q240
   have q242 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q152 _ q241
   have q243 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329600966607
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135
     (Real.log 1))) _ q242
   let q244 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q22
   have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q21 + q244 + q156 + q225) _ q243
   have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q225 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7098368000000 _ q23 q156 q22 (@OAI.NumberTheory.HeckeWeil.Money.payRight 7098368000000 q244 _ q21 q22
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 7098368000000 q22)))
   have q247 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q232 _ q246
   have q248 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q245 q247
   have q249 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q225 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7098368000000 _ _ q156 q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7098368000000 q21 _ q244 q20
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 7098368000000 7098368000000 q20)))
   let q250 := q152 + (OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + (q211 + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999084711105548239 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))))
   let q251 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329600966607
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135
     (Real.log 1)) + q250
   have q252 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q251 _ q249
   have q253 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 100 99) q197
   have q254 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast l)
   have q255 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 101 2
   have q256 := (by norm_num : (@Eq ℝ (Nat.cast 101 / 10 ^ 2) (Nat.cast 101 * (10 ^ 2)⁻¹) :))
   have q257 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 100
   have q258 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 2
   have q259 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
   have q260 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
   have q261 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q259 q260
   have q262 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 1
   have q263 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl
   have q264 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q262 q263
   have q265 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q261 q264
   have q266 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q258 q265
   have q267 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q266
   have q268 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99 0
   have q269 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q267 q268
   have q270 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q257 q269
   have q271 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 100 0 0 99 100 99 rfl
   have q272 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q270 q271
   have q273 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q256 q272
   have q274 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q255 q273
   have q275 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q10 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q8 q8 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q8 _)) q274
   have q276 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q2 _ _ q254 q275
   have q283 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 329600966607 1023897600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q284 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135 (Real.log 1)) _ q283
   have q285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q284
   have q286 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q250 _ q285
   let q287 := OAI.NumberTheory.HeckeWeil.Money.scale 14196736000000 q20 + q244
   let q288 := q287 + q156
   let q289 := q288 + q225
   have q290 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q289 _ q286
   let q291 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 329600966607 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135 (Real.log 1)) + q250 + q289
   have q292 := OAI.NumberTheory.HeckeWeil.Money.payScale 102389760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q291 (q251 + q289) (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q290
   let q293 := OAI.NumberTheory.HeckeWeil.Money.scale 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 329600966607 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135 (Real.log 1)) + q250 + q289
   have q294 := OAI.NumberTheory.HeckeWeil.Money.payScale 102389760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q291 q293 1
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q289 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q250 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ _ _ q4)))
   have q295 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q292 q294 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q297 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 329600966607 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q298 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135 (Real.log 1)) _ q297
   have q299 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q298
   have q300 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q250 _ q299
   have q301 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q289 _ q300
   let q302 := OAI.NumberTheory.HeckeWeil.Money.scale 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135 (Real.log 1)) + q250
   let q303 := q302 + q289
   have q304 := OAI.NumberTheory.HeckeWeil.Money.payScale 17328267 19021 q303 q293 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q301
   have q305 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q63
   have q306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q224 _ q305
   have q307 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q306
   have q308 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ q307
   have q309 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q302 _ q308
   let q310 := q224 + (OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   have q311 := OAI.NumberTheory.HeckeWeil.Money.payScale 17328267 4096 q303 (q302 + (q288 + (q59 + q310))) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q309
   have q312 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q313 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q304 q311 q312
   have q314 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q288 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70976581632 q34 q59 q310 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70976581632 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 70976581632 70976581632 _)))
   have q315 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q302 _ q314
   let q316 := q34 + q310
   have q317 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q316 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 70976581632 q156 _ q287 q28 (@OAI.NumberTheory.HeckeWeil.Money.payRight 70976581632 q112 q29 q155 q28
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 70976581632 q28)))
   have q318 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q302 _ q317
   have q319 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q315 q318 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q24 (@Real.exp_pos _) q144)
   have q320 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999084711105548239 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q321 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q211 _ q320
   have q322 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q321
   have q323 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q152 _ q322
   have q324 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135 (Real.log 1))) _ q323
   let q325 := q287 + (q155 + q29) + q316
   have q326 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q325 _ q324
   have q327 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999099120771293135 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999084711105548239
     (Real.log 1)
   have q328 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q327
   have q329 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q328
   let q330 := OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + (q211 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   let q331 := q152 + q330
   have q332 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q331 _ q329
   have q333 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q325 _ q332
   have q334 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q344 := fun (q335 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q336 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q338 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) q335 :);
     have q339 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) q336 :); have q342 := (fun (q337 : 1 ≤ Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q340 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q339
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) q337) :); have q341 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q338 q340 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q341 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q342 :)
   have q345 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q344 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q346 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q334 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) q132 q345
   have q347 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q326 q333 q346
   have q348 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q319 q347
   have q349 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q313 q348
   have q351 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q316 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 70976581632 q30 _ q287 q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70976581632 q27 q155 q29 q26
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 70976581632 70976581632 q26)))
   have q352 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2047795199999999999999999999999999999999999999999999999999999999999999999999999999999999999999998183831876841374 (Real.log 1)) + q331) _ q351
   have q353 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q330 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70976581632 q151 _ q12 q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 70976581632 q9))
   have q354 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2047795199999999999999999999999999999999999999999999999999999999999999999999999999999999999999998183831876841374 (Real.log 1))) _ q353
   let q355 := q287 + q30 + q316
   have q356 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q355 _ q354
   have q357 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q352 q356 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q25 q26 q169 _ q8 q9 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q8) q146 q195)
   have q358 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091951426711503 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091880450129871
     (Real.log 1)
   have q359 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q358
   have q360 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q359
   let q361 := q13 + q330
   have q362 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q361 _ q360
   have q363 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q355 _ q362
   have q364 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091880450129871 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q365 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091951426711503 (Real.log 1)) _ q364
   have q366 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q365
   have q367 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q361 _ q366
   have q368 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q355 _ q367
   have q369 := OAI.NumberTheory.HeckeWeil.Money.payScale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091880450129871 1
     (OAI.NumberTheory.HeckeWeil.Money.scale 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091951426711503 (Real.log 1)) + q361 + q355)
     (OAI.NumberTheory.HeckeWeil.Money.scale 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091880450129871
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091951426711503
     (Real.log 1)) + q361 + q355) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q368
   have q370 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091880450129871 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q371 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q211 _ q370
   have q372 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q371
   have q373 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q13 _ q372
   have q374 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091880450129871
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091951426711503
     (Real.log 1))) _ q373
   have q375 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q355 _ q374
   have q376 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q369 q375
   have q377 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q334 1
   have q383 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
   have q384 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q383
   have q390 := fun (q378 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q379 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q381 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) q378 :);
     have q382 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) q379 :); have q388 := (fun (q380 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
     have q385 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) q384 q380 :); have q386 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q382 q385 :); have q387 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q381 q386 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q387 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q388 :)
   have q391 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q390 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q392 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q377 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q391
   have q393 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q363 q376 q392
   have q394 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q357 q393
   have q395 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091880450129871 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q205
   have q396 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 70976581632 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q395
   have q397 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q13 _ q396
   have q398 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091880450129871
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091951426711503
     (Real.log 1))) _ q397
   have q399 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q355 _ q398
   have q400 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q316 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7098368000000 q287 _ q30 q22 (@OAI.NumberTheory.HeckeWeil.Money.payRight 7098368000000 q244 _ _ q22
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 7098368000000 q22)))
   let q401 := OAI.NumberTheory.HeckeWeil.Money.scale 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091880450129871
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091951426711503
     (Real.log 1)) + q17
   have q402 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q401 _ q400
   have q404 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q316 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7098368000000 q23 _ q30 q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7098368000000 q21 _ _ q20
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 7098368000000 7098368000000 q20)))
   have q405 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q401 _ q404
   have q406 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091880450129871 908591104000000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q407 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1023897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999091951426711503 (Real.log 1)) _ q406
   have q408 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 709765816320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70976581632
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q407
   have q409 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q408
   let q410 := q31 + q316
   have q411 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q410 _ q409
   have q412 := OAI.NumberTheory.HeckeWeil.Money.payScale 7098368000000 128 (q401 + q410) (q42 + q410) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q411
   have q413 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7098368000000 q34 _ q310 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 7098368000000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 7098368000000 7098368000000 _)))
   have q414 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ q413
   have q415 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q412 q414
   have q416 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q19
   have q417 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q33
   have q418 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q417 128
   let q420 := q32 ^ 200000000
   let q421 := Real.log q420
   let q424 := HPow.hPow (β := ℝ) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast l)
   let q425 := Real.log q424
   let q432 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 q8
   let q434 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 q33
   have q435 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1151776058347629603871148817732918575104 q421
   have q436 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q435
   let q437 := OAI.NumberTheory.HeckeWeil.Money.scale 1151776058347629603871148817732918575104 q425
   have q438 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q437 _ q436
   let q439 := OAI.NumberTheory.HeckeWeil.Money.scale 1151776058347629603871148817732918575104 q19 + OAI.NumberTheory.HeckeWeil.Money.scale 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log 1)
   have q440 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q439 _ q438
   let q441 := OAI.NumberTheory.HeckeWeil.Money.scale 391929083297400325525485384804566801643246262019763070002820590280513289191424 q8
   let q442 := OAI.NumberTheory.HeckeWeil.Money.scale 1333665561295930321774991728388842757540498718015289245549812133607341649478897558009469676193328439741888368937533440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + q441
   let q443 := q442 + (OAI.NumberTheory.HeckeWeil.Money.scale 133366556129593032177499172838884275754049871801528924554981213360734164947889755800946967619332843974188836893753344
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 230355211669525920774229763546583715020800000000 q33 + OAI.NumberTheory.HeckeWeil.Money.scale 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   have q444 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q443 _ q440
   have q445 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 230355211669525920774229763546583715020800000000 230355211669525920774229763546583715020800000000 q33
   have q446 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q445
   have q447 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 133366556129593032177499172838884275754049871801528924554981213360734164947889755800946967619332843974188836893753344
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q446
   have q448 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q442 _ q447
   let q449 := OAI.NumberTheory.HeckeWeil.Money.scale 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q421
   let q450 := q437 + q449
   let q451 := q439 + q450
   have q452 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q451 _ q448
   let q453 := OAI.NumberTheory.HeckeWeil.Money.scale 460710423339051841548459527093167430041600000000 q33
   let q454 := q453 + OAI.NumberTheory.HeckeWeil.Money.scale 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q455 := OAI.NumberTheory.HeckeWeil.Money.scale 133366556129593032177499172838884275754049871801528924554981213360734164947889755800946967619332843974188836893753344
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q454
   let q456 := q442 + q455
   let q457 := q456 + q451
   have q458 := OAI.NumberTheory.HeckeWeil.Money.payScale 1151776058347629603871148817732918575104 200000000 (q443 + q451) q457 q33 q452
   have q461 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q451 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1333665561295930321774991728388842757540498718015289245549812133607341649478897558009469676193328439741888368937533440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q442 q455 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1333665561295930321774991728388842757540498718015289245549812133607341649478897558009469676193328439741888368937533440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q441 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1333665561295930321774991728388842757540498718015289245549812133607341649478897558009469676193328439741888368937533440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   let q462 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q441
   let q463 := q462 + q455 + q451
   have q464 := OAI.NumberTheory.HeckeWeil.Money.payScale 133366556129593032177499172838884275754049871801528924554981213360734164947889755800946967619332843974188836893753344 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q463 q457 1 q461
   have q465 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q451 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 133366556129593032177499172838884275754049871801528924554981213360734164947889755800946967619332843974188836893753344 q455 _ q462 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 133366556129593032177499172838884275754049871801528924554981213360734164947889755800946967619332843974188836893753344 _ _ q454 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 133366556129593032177499172838884275754049871801528924554981213360734164947889755800946967619332843974188836893753344 133366556129593032177499172838884275754049871801528924554981213360734164947889755800946967619332843974188836893753344 _)))
   let q466 := OAI.NumberTheory.HeckeWeil.Money.scale 266733112259186064354998345677768551508099743603057849109962426721468329895779511601893935238665687948377673787506688
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q454
   let q467 := q462 + q466
   have q468 := OAI.NumberTheory.HeckeWeil.Money.payScale 133366556129593032177499172838884275754049871801528924554981213360734164947889755800946967619332843974188836893753344 1 q463 (q467 + q451)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q465
   have q471 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1151776058347629603871148817732918575104 q19
   have q472 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log 1)) _ q471
   have q473 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q450 _ q472
   have q474 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q467 _ q473
   let q475 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q19 + OAI.NumberTheory.HeckeWeil.Money.scale 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log 1)
   have q476 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q475 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1151776058347629603871148817732918575104 q437 _ q449 q425
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1151776058347629603871148817732918575104 1151776058347629603871148817732918575104 q425))
   have q477 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q467 _ q476
   have q479 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q480 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q453 _ q479
   have q481 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 266733112259186064354998345677768551508099743603057849109962426721468329895779511601893935238665687948377673787506688
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q480
   have q482 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q462 _ q481
   let q483 := OAI.NumberTheory.HeckeWeil.Money.scale 2303552116695259207742297635465837150208 q425
   let q484 := q475 + (q483 + q449)
   have q485 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _ q482
   let q486 := OAI.NumberTheory.HeckeWeil.Money.scale 266733112259186064354998345677768551508099743603057849109962426721468329895779511601893935238665687948377673787506688
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q453 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q487 := q462 + q486 + q484
   have q488 := OAI.NumberTheory.HeckeWeil.Money.payScale 192392608380832418028706250488869411070470097809476232768293729602905604367988684075226439150797524486712113233920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q487
     (q467 + q484) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q485
   have q489 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1333665561295930321774991728388842757540498718015289245549812133607341649478897558009469676193328439741888368937533440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q490 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q441 _ q489
   have q491 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q486 _ q490
   have q492 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _ q491
   let q493 := q442 + q486
   have q494 := OAI.NumberTheory.HeckeWeil.Money.payScale 192392608380832418028706250488869411070470097809476232768293729602905604367988684075226439150797524486712113233920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q487
     (q493 + q484) 1 q492
   have q496 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q475 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q449 q483 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   have q497 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q493 _ q496
   have q498 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log 1)
   have q499 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q19) _ q498
   have q500 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q483 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q421)) _ q499
   have q501 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q493 _ q500
   have q506 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q493 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q486 q466 q442 _ q481)))
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q484 _ _ q496)
   let q509 := q437 + (OAI.NumberTheory.HeckeWeil.Money.scale 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 1151776058347629603871148817732918575104 q421)
   let q510 := q475 + q509
   have q511 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q510 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 133366556129593032177499172838884275754049871801528924554981213360734164947889755800946967619332843974188836893753344 q455 q466 q442 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 133366556129593032177499172838884275754049871801528924554981213360734164947889755800946967619332843974188836893753344 _ _ q454 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 133366556129593032177499172838884275754049871801528924554981213360734164947889755800946967619332843974188836893753344 133366556129593032177499172838884275754049871801528924554981213360734164947889755800946967619332843974188836893753344 _)))
   let q512 := q442 + q466
   have q513 := OAI.NumberTheory.HeckeWeil.Money.payScale 391929083297400325525485384804566801643246262019763070002820590280513289191424 340282366920938463463374607431768211456 (q456 + q510) (q512 + q510)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q511
   have q514 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q510 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 391929083297400325525485384804566801643246262019763070002820590280513289191424 q442 _ q455 q8
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 391929083297400325525485384804566801643246262019763070002820590280513289191424 q441 _ _ q8
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 391929083297400325525485384804566801643246262019763070002820590280513289191424 391929083297400325525485384804566801643246262019763070002820590280513289191424 q8)))
   have q516 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1151776058347629603871148817732241621979 q19
   have q517 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log 1)) _ q516
   have q518 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q509 _ q517
   have q519 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q456 _ q518
   have q521 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1151776058347629603871148817732241621979 676953125 q19
   have q522 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1923926083808324180287062504888694110704700978094762327682937296029056043679886840752264391507975244867121132339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log 1)) _ q521
   have q523 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q509 _ q522
   have q524 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q443 _ q523
   have q532 := fun (q419 : q421 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q33) (q422 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q423 : q425 = q19) (q426 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q427 : Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q428 : Real.log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q429 : q425 ≤ q421) (q430 : OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) < q8) (q431 : q432 < q19) =>
     have q459 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q419 :); have q460 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q444 q458 q459 :); have q469 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q464 q468
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q422) :); have q470 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q460 q469 :); have q478 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q474 q477
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q423) :); have q495 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q488 q494 q426 :); have q502 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q497 q501 q427 :);
     have q503 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q495 q502 :); have q504 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q478 q503 :); have q505 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q470 q504 :);
     have q507 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q501 q506 q428 :); have q508 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q507
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 1151776058347629603871148817732918575104 _ _ _ q425 q421 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1151776058347629603871148817732918575104 _ q484 _ q425 q476)
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1151776058347629603871148817732918575104 _ _ _ q421 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1151776058347629603871148817732918575104 q450 _ q475 q421 q438)) q429) :);
     have q515 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q513 q514 q430 :); have q520 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 1151776058347629603871148817732241621979 340282366920938463463374607431768211456 _ _ q8 q514) q519 q431 :); have q530 := (fun (q433 : q434 < q19) =>
     have q525 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 676953125 340282366920938463463374607431768211456 _ _ q33
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 230355211669525920774229763546583715020800000000 q443 q456 _ q33 q448)) q524 q433 :); have q526 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q520 q525 :);
     have q527 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q515 q526 :); have q528 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q508 q527 :); have q529 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q505 q528 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q529 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q530 :)
   have q533 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q32 200000000
   have q534 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q535 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast l) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q536 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q535 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q187)
   have q537 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q424
   have q538 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q420
   have q539 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ (Nat.cast l) q187
   let q541 : ℝ := Nat.cast (ParamV.D A.u)
   have q545 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q541
   have q546 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q420) _ q545
   have q547 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q424) _ q546
   have q548 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q420
   have q549 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q541) _ q548
   have q550 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q424) _ q549
   have q556 := fun (q540 : q541 = q420) (q542 : q424 ≤ q541) => have q544 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q540 :); have q551 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q547 q550 q544 :); have q554 := (fun
     (q543 : q420 < q424) => have q552 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q420 q424 q550 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q424
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q424)) q543) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q424 q541 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q424
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q424)) q547 q542) :); have q553 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q551 q552 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q553 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q554 :)
   have q557 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q541
   have q558 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q32 Param.B
   have q559 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q32 (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q558 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q420
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q32 q32 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q32) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199999999))
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q32 199999999))
   have q560 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q557 q559
   have q561 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q560 (ParamV.D_real A.u)
   have q562 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 l
   have q563 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (Nat.cast 2) l
   have q564 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q260 q254
   have q565 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q563 q564
   have q566 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q562 q565
   have q567 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q566 q557
   have q568 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q567 (Nat.le_of_dvd (ParamV.D_pos A.u) hl)
   have q569 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q556 q561 q568
   have q570 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q537 _ _ _ q538 q539 q569
   have q577 := fun (q571 : OAI.NumberTheory.HeckeWeil.Money.scale 128 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) < q9) (q572 : 0 < q8) => have q575 := (fun
     (q573 : q8 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q8 q9 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q8) _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) 128) q572 q573) q571 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q575 :)
   let q582 := Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q28
   have q591 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q592 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q591
   let q593 := OAI.NumberTheory.HeckeWeil.Money.scale 3549184 q9
   let q594 := q593 + OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998366657898 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q595 := OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998366657898 (Real.log 1) + q594
   have q596 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q595 _ q592
   let q597 := OAI.NumberTheory.HeckeWeil.Money.scale 3549184 q26
   let q598 := OAI.NumberTheory.HeckeWeil.Money.scale 3549184 q28
   let q599 := q598 + OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q600 := q597 + q599
   let q601 := q600 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
   have q602 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q601 _ q596
   let q603 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q595
   let q604 := q603 + q601
   let q605 := OAI.NumberTheory.HeckeWeil.Money.scale 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q595 + q601
   have q606 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549184 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q604 q605 1 q602
   have q607 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549184 3549184 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q608 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q607
   have q609 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q608
   have q610 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q595 _ q609
   have q611 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q601 _ q610
   have q612 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549184 1 q604 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q595 + q601) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q611
   have q614 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549184 q599 _ q597 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549184 _ _ q598 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549184 3549184 _)))
   have q615 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q603 _ q614
   have q617 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3549184 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q618 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q617
   let q619 := q597 + (q598 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   have q620 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q619 _ q618
   have q621 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q603 _ q620
   have q622 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 354918400 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q623 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q622
   have q624 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q623
   have q625 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q595 _ q624
   let q626 := q619 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
   have q627 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q626 _ q625
   let q628 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000354918400
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q595
   let q629 := q628 + q626
   have q630 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549184 100 (q603 + q626) q629 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q627
   have q631 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549184 3549184 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0))
   have q632 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q631
   have q633 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q632
   have q634 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q619 _ q633
   have q635 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q628 _ q634
   have q636 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q630 q635
   have q640 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q641 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0))) _ q640
   have q642 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q641
   have q643 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q619 _ q642
   have q644 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q628 _ q643
   let q645 := q619 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
   have q646 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549184 50 q629 (q628 + q645) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q644
   have q647 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998366657898 3549184 (Real.log 1)
   have q648 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q594 _ q647
   have q649 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000354918400
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q648
   have q650 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q645 _ q649
   have q651 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q646 q650
   have q653 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998363108714 3549184 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q654 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q593 _ q653
   have q655 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998370207082 (Real.log 1)) _ q654
   have q656 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000354918400
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q655
   let q657 := q112 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q658 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q597 + q657 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q656
   have q659 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549184 q657 _ q597 q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3549184 q112 q598 _ q28
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3549184 q28)))
   have q660 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000354918400
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998370207082
     (Real.log 1) + q594)) _ q659
   have q661 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q658 q660
   have q662 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3549184 q597 _ q657 q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549184 3549184 q26))
   let q663 := OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998370207082
     (Real.log 1) + (q593 + OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998363108714 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   let q664 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000354918400
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q663
   have q665 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q664 _ q662
   have q667 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 354918400 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q668 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q667
   have q669 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q668
   have q670 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q663 _ q669
   let q671 := OAI.NumberTheory.HeckeWeil.Money.scale 7098368 q26
   let q672 := q671 + q657 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
   have q673 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q672 _ q670
   let q674 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q663 + q672
   have q675 := OAI.NumberTheory.HeckeWeil.Money.payScale 5120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q674 (q664 + q672) (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q673
   let q676 := OAI.NumberTheory.HeckeWeil.Money.scale 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q663
   have q677 := OAI.NumberTheory.HeckeWeil.Money.payScale 5120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q674 (q676 + q672) 1
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q672 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q663 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ _ _ q591)))
   have q682 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549184 _ q657 q671 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549184 _ _ q112 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549184 3549184 _)))
   have q683 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q676 _ q682
   have q684 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549184 _ q599 q671 q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3549184 q112 q598 _ q28
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3549184 q28)))
   have q685 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q676 _ q684
   have q687 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998363108714 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q688 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q593 _ q687
   have q689 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998370207082 (Real.log 1)) _ q688
   have q690 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q689
   let q691 := q671 + q599 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
   have q692 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q691 _ q690
   have q693 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998370207082 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998363108714
     (Real.log 1)
   let q694 := q593 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q695 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q694 _ q693
   have q696 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q695
   have q697 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q691 _ q696
   have q699 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549184 3549184 q26
   have q700 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q599 _ q699
   have q701 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q700
   have q702 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999996733315796 (Real.log 1) + q694)) _ q701
   have q703 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3549184 3549184 q9
   have q704 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q703
   have q705 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999996733315796 (Real.log 1)) _ q704
   have q706 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q705
   let q707 := q600 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
   have q708 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q707 _ q706
   have q712 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998366657898 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998366657898
     (Real.log 1)
   let q713 := OAI.NumberTheory.HeckeWeil.Money.scale 7098368 q9
   let q714 := q713 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q715 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q714 _ q712
   have q716 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q715
   have q717 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q707 _ q716
   have q718 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 354918400 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998366657898 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q719 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q718
   have q720 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ q719
   let q721 := OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998366657898 (Real.log 1) + q714
   have q722 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q721 _ q720
   have q723 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q707 _ q722
   have q724 := OAI.NumberTheory.HeckeWeil.Money.payScale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998366657898 1
     (OAI.NumberTheory.HeckeWeil.Money.scale 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q721 + q707)
     (OAI.NumberTheory.HeckeWeil.Money.scale 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998721576298
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q721 + q707) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q723
   have q725 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998366657898 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q726 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q713 _ q725
   have q727 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998366657898 (Real.log 1)) _ q726
   have q728 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998721576298
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q727
   have q729 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q707 _ q728
   have q730 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q724 q729
   have q732 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998366657898 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q703
   have q733 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998366657898 (Real.log 1)) _ q732
   have q734 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998721576298
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q733
   have q735 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q707 _ q734
   have q736 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998721576298 454295552 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q737 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q736
   have q738 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ q737
   have q739 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q595 _ q738
   have q740 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q707 _ q739
   let q741 := OAI.NumberTheory.HeckeWeil.Money.scale 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999175871850
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q595
   have q742 := OAI.NumberTheory.HeckeWeil.Money.payScale 3549184 128
     (OAI.NumberTheory.HeckeWeil.Money.scale 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998721576298
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q595 + q707) (q741 + q707) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q740
   have q743 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q742 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549184 q707 _ q741 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3549184 _ _ q600 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3549184 _ _ _ _ q617)))
   let q745 := q741 + q601
   have q746 := OAI.NumberTheory.HeckeWeil.Money.payScale 43325 4096 q745 (q741 + (q600 + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 3549184 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200 q601 _ q741 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200 _ _ q600 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200 _ _ _ _ q641)))
   have q747 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999175871850 824128150 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q748 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3549184
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q747
   have q749 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 35491840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ q748
   have q750 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q595 _ q749
   have q751 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q601 _ q750
   have q752 := OAI.NumberTheory.HeckeWeil.Money.payScale 43325 19022 q745 q605 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q751
   have q760 := fun (q578 : Real.log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q579 : q26 ≤ q9)
     (q580 : Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q581 : q26 = q582) (q583 : Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q28) (q584 : OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 19022 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q585 : Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0) = OAI.NumberTheory.HeckeWeil.Money.scale 50 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (q586 : Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7888609052210118054117285652827862296732064351090230047702789306640624 0))
     (q587 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q588 : Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q589 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) =>
     have q613 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q606 q612 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q589) :); have q616 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q611 q615
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q588) :); have q637 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q621 q636 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q586) :);
     have q638 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q616 q637 :); have q639 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q613 q638 :); have q652 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q635 q651
     (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q585) :); have q666 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q661 q665 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q581) :);
     have q678 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q675 q677 q587 :); have q679 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q666 q678 :); have q680 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q652 q679 :);
     have q681 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q639 q680 :); have q686 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q683 q685 q583 :);
     have q698 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q692 q697 q580 :); have q709 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q702 q708 q579 :);
     have q710 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q698 q709 :); have q711 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q686 q710 :); have q731 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q717 q730 q578 :);
     have q753 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q746 q752 q584 :); have q758 := (fun (q590 : q9 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 128 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) =>
     have q744 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q735 q743 q590 :); have q754 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q744 q753 :); have q755 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q731 q754 :);
     have q756 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q711 q755 :); have q757 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q681 q756 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q757 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q758 :)
   have q761 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q762 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 7888609052210118054117285652827862296732064351090230047702789306640624 24 50 0 rfl
   have q763 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 1 100 7888609052210118054117285652827862296732064351090230047702789306640624 rfl
   have q764 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q760 q392 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q25 q26 q169 _ q8 q9 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q8) q146 q195) q346 q147
     (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q24 (@Real.exp_pos _) q144) q761 q762 q763 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper (@Real.log_exp _) q534
   have q765 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q577 q764 q196
   let q767 := OAI.NumberTheory.HeckeWeil.Money.scale 128 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q9
   have q773 := fun (q766 : q767 < q20) (q768 : 0 < q19) => have q771 := (fun (q769 : q19 ≤ q432) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q19 q20 q416 _ q432 q767
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q8 q9 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q8) 128) q768 q769) q766 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q771 :)
   have q791 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q792 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q791
   have q793 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004763173029 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914620997797 (Real.log 1)) _ q792
   let q794 := OAI.NumberTheory.HeckeWeil.Money.scale 716935168 q11
   let q795 := OAI.NumberTheory.HeckeWeil.Money.scale 716935168 q9 + q794
   let q796 := OAI.NumberTheory.HeckeWeil.Money.scale 709836800 q14
   let q797 := OAI.NumberTheory.HeckeWeil.Money.scale 716935168 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q796
   let q798 := q795 + q797
   have q799 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q798 _ q793
   let q800 := OAI.NumberTheory.HeckeWeil.Money.scale 709836800 q20
   let q801 := OAI.NumberTheory.HeckeWeil.Money.scale 709836800 q22
   let q802 := q801 + q671
   let q803 := OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913904062629 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q800 + q802
   let q804 := OAI.NumberTheory.HeckeWeil.Money.scale 7098368 q28
   let q805 := q804 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 716935168 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 716935168 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   let q806 := q803 + q805
   have q807 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q806 _ q799
   let q808 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004763173029
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914620997797 (Real.log 1)) + q798
   let q809 := q808 + q806
   have q810 := OAI.NumberTheory.HeckeWeil.Money.payScale 7098368 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q809
     (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004763173029
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914620997797
     (Real.log 1)) + q798 + q806) 1 q807
   have q811 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 7098368 7098368 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q812 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q811
   have q813 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004763173029 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914620997797 (Real.log 1)) _ q812
   have q814 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q798 _ q813
   have q815 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q806 _ q814
   have q816 := OAI.NumberTheory.HeckeWeil.Money.payScale 7098368 1 q809 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 14196736
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004763173029
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914620997797
     (Real.log 1)) + q798 + q806) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q815
   have q818 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q819 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q804 _ q818
   have q820 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 716935168 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 716935168 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q819
   have q821 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q803 _ q820
   have q822 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q808 _ q821
   have q825 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914620997797 1433870336 (Real.log 1)
   have q826 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004763173029 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q825
   have q827 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q826
   have q828 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q798 _ q827
   let q829 := q804 + OAI.NumberTheory.HeckeWeil.Money.scale 14196736 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q830 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q803 + (q829 + (OAI.NumberTheory.HeckeWeil.Money.scale 716935168 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 716935168 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _ q828
   have q832 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 716935168 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q833 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q832
   have q834 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q829 _ q833
   have q835 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q803 _ q834
   let q836 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004763173029
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999916054868133 (Real.log 1)) + q798
   have q837 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q836 _ q835
   let q838 := q803 + (q829 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
   have q839 := OAI.NumberTheory.HeckeWeil.Money.payScale 716935168 1 (q836 + q838) (q836 + (q803 + (q829 + (OAI.NumberTheory.HeckeWeil.Money.scale 716935168 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q837
   have q840 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 716935168 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
   have q841 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 716935168 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q840
   have q842 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q829 _ q841
   have q843 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q803 _ q842
   have q844 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q836 _ q843
   have q845 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q839 q844
   have q846 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004763173029
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999916054868133 (Real.log 1))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 716935168 q797 _ q795 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 716935168 _ _ q796 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 716935168 716935168 _)))
   have q847 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q838 _ q846
   have q851 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003329302693 1433870336 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q852 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999915337932965 (Real.log 1)) _ q851
   have q853 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q852
   let q854 := OAI.NumberTheory.HeckeWeil.Money.scale 1433870336 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q796
   let q855 := q795 + q854
   have q856 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q855 _ q853
   have q857 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q838 _ q856
   let q858 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003329302693
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999915337932965 (Real.log 1)) + q855
   have q859 := OAI.NumberTheory.HeckeWeil.Money.payScale 716935168 2 (q858 + q838) (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004763173029
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999915337932965
     (Real.log 1)) + q855 + q838) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q857
   have q860 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999915337932965 716935168 (Real.log 1)
   have q861 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004763173029 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q860
   have q862 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q861
   have q863 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q855 _ q862
   have q864 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q838 _ q863
   have q865 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q859 q864
   have q866 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q840
   have q867 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q829 _ q866
   have q868 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q803 _ q867
   have q869 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q858 _ q868
   have q871 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913896964261 7098368 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q872 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q800 _ q871
   have q873 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q802 _ q872
   let q874 := q112 + OAI.NumberTheory.HeckeWeil.Money.scale 14196736 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q875 := q874 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 716935168 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
   have q876 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q875 _ q873
   have q877 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q858 _ q876
   have q878 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 7098368 q28
   have q879 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 14196736 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q878
   have q880 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 716935168 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q879
   have q881 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q803 _ q880
   have q882 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q858 _ q881
   have q883 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q877 q882
   have q884 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 7098368 7098368 q26
   have q885 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q801 _ q884
   let q886 := OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913896964261 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q800
   have q887 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q886 _ q885
   have q888 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q875 _ q887
   have q889 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q858 _ q888
   have q892 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 716935168 716935168 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   have q893 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q796 _ q892
   let q894 := q151 + q794
   have q895 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q894 _ q893
   have q896 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003329302693
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999915337932965 (Real.log 1))) _ q895
   let q897 := OAI.NumberTheory.HeckeWeil.Money.scale 14196736 q26
   let q898 := q886 + (q801 + q897) + q875
   have q899 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q898 _ q896
   have q900 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q854 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 716935168 q151 _ q794 q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 716935168 q9))
   have q901 := OAI.NumberTheory.HeckeWeil.Money.payRight 716935168 (q894 + q854) q855 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003329302693
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999915337932965 (Real.log 1))) q9 q900
   have q902 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q898 _ q901
   have q903 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q899 q902
   have q904 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003329302693
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999915337932965 (Real.log 1))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 716935168 q894 _ q797 q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 716935168 q794 _ q151 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 716935168 716935168 q11)))
   have q905 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q898 _ q904
   have q907 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003329302693
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999915337932965 (Real.log 1))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 709836800 q797 _ q894 q14 (@OAI.NumberTheory.HeckeWeil.Money.payRight 709836800 q796 _ _ q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 709836800 709836800 q14)))
   have q908 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q898 _ q907
   let q909 := OAI.NumberTheory.HeckeWeil.Money.scale 716935168 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1419673600 q14
   let q910 := q894 + q909
   let q911 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003329302693
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999915337932965 (Real.log 1)) + q910
   have q912 := OAI.NumberTheory.HeckeWeil.Money.payScale 7098368 100 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003329302693
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999915337932965
     (Real.log 1)) + (q894 + q797) + q898) (q911 + q898) q14 q908
   have q917 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913187127461 709836800 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q918 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q800 _ q917
   let q919 := q244 + q897
   have q920 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q919 _ q918
   have q921 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q875 _ q920
   have q922 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q911 _ q921
   have q923 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 709836800 q22
   have q924 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q897 _ q923
   have q925 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q886 _ q924
   have q926 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q875 _ q925
   have q927 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q911 _ q926
   have q928 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q922 q927
   have q929 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 709836800 709836800 q20
   have q930 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913187127461 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q929
   have q931 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q919 _ q930
   have q932 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q875 _ q931
   have q933 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q911 _ q932
   have q935 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3329302693 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q936 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999915337932965 (Real.log 1)) _ q935
   have q937 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q936
   have q938 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q910 _ q937
   let q939 := OAI.NumberTheory.HeckeWeil.Money.scale 1419673600 q20
   let q940 := OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913187127461 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q939 + q919
   let q941 := q940 + q875
   have q942 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q941 _ q938
   let q943 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 3329302693 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999915337932965 (Real.log 1)) + q910 + q941
   have q944 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q943 (q911 + q941) (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q942
   let q945 := OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 3329302693 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999915337932965 (Real.log 1)) + q910 + q941
   have q946 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q943 q945 1
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q941 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q910 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ _ _ q792)))
   have q949 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3329302693 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q950 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999915337932965 (Real.log 1)) _ q949
   have q951 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q950
   have q952 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q910 _ q951
   have q953 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q941 _ q952
   let q954 := OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999915337932965 (Real.log 1)) + q910
   let q955 := q954 + q941
   have q956 := OAI.NumberTheory.HeckeWeil.Money.payScale 175033 19021 q955 q945 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q953
   have q957 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q954 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 716935168 q875 _ q940 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 716935168 _ _ q874 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 716935168 _ _ _ _ q832)))
   have q958 := OAI.NumberTheory.HeckeWeil.Money.payScale 175033 4096 q955 (q954 + (q940 + (q874 + (OAI.NumberTheory.HeckeWeil.Money.scale 716935168 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 716935168 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))) (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q957
   have q960 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 716935168 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 716935168 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 7098368 _ _ q112 _ q818)
   have q961 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q940 _ q960
   have q962 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q954 _ q961
   have q963 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q954 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 7098368 _ q805 q940 q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7098368 q657 _ _ q28
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7098368 q112 q804 _ q28 q878)))
   have q967 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913187127461 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q968 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q939 _ q967
   have q969 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q919 _ q968
   have q970 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q805 _ q969
   have q971 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q954 _ q970
   have q972 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999915337932965 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913187127461
     (Real.log 1)
   have q973 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q972
   have q974 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q973
   have q975 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q910 _ q974
   let q976 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q939
   have q977 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q976 + q919 + q805) _ q975
   have q979 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999828525060426 (Real.log 1)) + q910) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7098368 _ _ q805 q26 (@OAI.NumberTheory.HeckeWeil.Money.payRight 7098368 _ q919 q976 q26 (@OAI.NumberTheory.HeckeWeil.Money.payRight 7098368 q671 q897 q244 q26 q884)))
   have q980 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999828525060426 (Real.log 1))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7098368 q894 _ q909 q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7098368 q151 q713 q794 q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 7098368 q9)))
   let q981 := q244 + q671
   let q982 := q976 + q981 + q805
   have q983 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q982 _ q980
   have q986 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914620997797 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913904062629
     (Real.log 1)
   have q987 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q986
   have q988 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q987
   let q989 := q713 + q794
   let q990 := q989 + q909
   have q991 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q990 _ q988
   have q992 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q982 _ q991
   have q993 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913904062629 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q994 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914620997797 (Real.log 1)) _ q993
   have q995 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q994
   have q996 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q990 _ q995
   have q997 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q982 _ q996
   let q998 := OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913904062629
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914620997797 (Real.log 1)) + q990
   have q999 := OAI.NumberTheory.HeckeWeil.Money.payScale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913904062629 1
     (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914620997797 (Real.log 1)) + q990 + q982)
     (q998 + q982) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q997
   have q1000 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q805 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913904062629 q976 _ q981 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913904062629 _ _ q939 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913904062629 _)))
   have q1001 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q998 _ q1000
   have q1002 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q999 q1001
   have q1004 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 709836800 709836800 q14
   have q1005 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 716935168 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q1004
   have q1006 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q989 _ q1005
   have q1007 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913904062629
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914620997797 (Real.log 1))) _ q1006
   let q1008 := OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913904062629 (Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q939
   have q1009 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1008 + q981 + q805) _ q1007
   have q1010 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q671 _ q923
   have q1011 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1008 _ q1010
   have q1012 := OAI.NumberTheory.HeckeWeil.Money.payLeft 709836800 (q1008 + q981) (q1008 + q802) q805 q22 q1011
   let q1013 := q989 + q797
   let q1014 := OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913904062629
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914620997797 (Real.log 1)) + q1013
   have q1015 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1014 _ q1012
   have q1017 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1014 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 709836800 q803 _ q805 q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 709836800 _ q1008 q802 q20
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 709836800 q800 q939 _ q20 q929)))
   have q1018 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999913904062629 90859110400 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1019 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914620997797 (Real.log 1)) _ q1018
   have q1020 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1019
   have q1021 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1013 _ q1020
   have q1022 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q806 _ q1021
   have q1023 := OAI.NumberTheory.HeckeWeil.Money.payScale 709836800 128 (q1014 + q806)
     (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004763173029
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914620997797
     (Real.log 1)) + q1013 + q806) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1022
   have q1024 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q797 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 709836800 q713 _ q794 q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 7098368 709836800 q9))
   have q1025 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7098368
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004763173029
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 102399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999914620997797 (Real.log 1))) _ q1024
   have q1026 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q806 _ q1025
   have q1027 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1023 q1026
   have q1036 := fun (q774 : q20 = Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q22) (q775 : q14 < q22) (q776 : OAI.NumberTheory.HeckeWeil.Money.scale 100 q14 = OAI.NumberTheory.HeckeWeil.Money.scale 101 q11)
     (q777 : q11 = Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + q9) (q778 : Real.log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q779 : q26 ≤ q9) (q780 : Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q781 : q26 = q582) (q782 : Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q28) (q783 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q784 : Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q785 : Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
     (q786 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q787 : Real.log 1 = 0) (q788 : Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q789 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) =>
     have q817 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q810 q816 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q789) :); have q823 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q815 q822
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q788) :); have q824 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q817 q823 :); have q831 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 1433870336 _) q830 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q787) :); have q848 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q845 q847
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q785) :); have q849 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q831 q848 :); have q850 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q824 q849 :);
     have q870 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q865 q869 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q784) :); have q890 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q883 q889
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q781) :); have q891 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q870 q890 :); have q906 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q903 q905
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq q11 _ q777) :); have q913 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 7098368 101 _ _ q11 q905) q912
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q776) :); have q914 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q906 q913 :); have q915 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q891 q914 :);
     have q916 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q850 q915 :); have q934 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q928 q933 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q20 _ q774) :);
     have q947 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q944 q946 q786 :); have q948 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q934 q947 :);
     have q959 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q956 q958 q783 :); have q964 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q962 q963 q782 :);
     have q965 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q959 q964 :); have q966 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q948 q965 :); have q978 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q971 q977 q780 :);
     have q984 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q979 q983 q779 :); have q985 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q978 q984 :);
     have q1003 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q992 q1002 q778 :); have q1016 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1009 q1015 q775 :); have q1034 := (fun (q790 : q20 ≤ q767) =>
     have q1028 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1017 q1027 q790 :); have q1029 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1016 q1028 :);
     have q1030 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1003 q1029 :); have q1031 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q985 q1030 :); have q1032 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q966 q1031 :);
     have q1033 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q916 q1032 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1033 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1034 :)
   have q1037 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl
   have q1038 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl
   have q1044 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 7098368000000 q316 _ q31 q35 (@OAI.NumberTheory.HeckeWeil.Money.payRight 7098368000000 q310 q37 q34 q35
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7098368000000 q224 q36 _ q35 q219)))
   let q1046 := Real.log (q7 ^ 100)
   let q1052 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q33
   let q1053 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q8 + q1052
   let q1054 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q25
   let q1055 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q171
   let q1056 := q1055 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q1046
   let q1057 := q1054 + q1056
   let q1058 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q8 + q1052 + q1057
   have q1059 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q1053 + q1057) q1058 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q8
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q8)))
   have q1060 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q1046
   have q1061 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1055 _ q1060
   have q1062 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1054 _ q1061
   have q1063 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1053 _ q1062
   have q1065 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q171
   have q1066 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q1046) _ q1065
   have q1067 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q177 _ q1066
   have q1068 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1053 _ q1067
   have q1074 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q177 _ q1061
   let q1075 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q8
   let q1076 := q1075 + q1052
   have q1077 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1076 _ q1074
   have q1078 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1075 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q33)
   let q1079 := q1075 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q33
   let q1080 := q177 + q1056
   have q1081 := OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q1076 q1079 q1080 q33 q1078
   have q1083 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q25
   have q1084 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1056 _ q1083
   have q1085 := OAI.NumberTheory.HeckeWeil.Money.payRight 68 q1080 q1057 q1079 q25 q1084
   have q1086 := OAI.NumberTheory.HeckeWeil.Money.payZero 68 (q1079 + q1080)
   have q1088 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1057 _ q1078
   have q1089 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q1076 + q1057) q1058 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 32 q1076 _ q1057 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 32 q1075 _ q1052 q8
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q8)))
   have q1096 := fun (q1045 : q1046 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q8) (q1047 : q171 = q25) (q1048 : q171 ≤ q8) (q1049 : q1046 ≤ q33) (q1050 : 0 < q25) =>
     have q1064 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1059 q1063 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q1046 _ q1045) :); have q1069 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1047 :);
     have q1070 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q1053 q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q177 q1054 _ q25
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q25))) q1068 q1069 :); have q1071 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1068 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q1053 _ _ q8
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 _ _ q1052 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q8))) q1048 :); have q1072 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1070 q1071 :);
     have q1073 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1064 q1072 :); have q1082 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1077 q1081 q1049 :);
     have q1087 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1086 q1085 q1050 :); have q1094 := (fun (q1051 : q33 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q8) =>
     have q1090 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1088 q1089 q1051 :); have q1091 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1087 q1090 :);
     have q1092 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1082 q1091 :); have q1093 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1073 q1092 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1093 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1094 :)
   have q1097 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q7 100
   have q1098 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ q7 q189 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q193))
   have q1099 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X A.u) 100
   have q1100 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q7 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q1099 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q7 99))
   have q1101 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q32
   have q1102 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q1100 q1101
   have q1103 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1102 (@And.left _ _ (@ParamV.P_bounds _))
   have q1104 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q1098 q1103
   have q1105 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1096 q1097 q188 q194 q1104 q146
   have q1106 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q8) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q8 q9
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q8) 5) _ _ _ q417 q196 q1105
   have q1107 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q33
   have q1108 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1000001 6
   have q1109 := (by norm_num : (@Eq ℝ (Nat.cast 1000001 / 10 ^ 6) (Nat.cast 1000001 * (10 ^ 6)⁻¹) :))
   have q1110 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1000000
   have q1111 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 6
   have q1112 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 5
   have q1113 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q259 q1112
   have q1114 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 5
   have q1115 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
   have q1116 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1114 q1115
   have q1117 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1113 q1116
   have q1118 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1111 q1117
   have q1119 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1118
   have q1120 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 999999 0
   have q1121 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1119 q1120
   have q1122 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1110 q1121
   have q1123 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
   have q1124 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1122 q1123
   have q1125 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1109 q1124
   have q1126 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1108 q1125
   have q1127 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q10 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q8 q8 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q8 _)) q1126
   have q1128 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L A.u) 1.000001) _ _ q1107 q1127
   have q1129 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1128 (@And.right _ _ (@ParamV.P_bounds _))
   have q1130 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q1106 q1129
   have q1131 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q414 q1044 q1130
   have q1137 := fun (q1 : ¬Nat.cast l ≤ q2) => have q277 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q276 q1 :); have q278 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q277 :);
     have q279 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q253 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q278) :); have q280 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q132 q279 :);
     have q281 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q280 :); have q282 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q248 q252 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q281) :);
     have q296 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q282 q295 :); have q350 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q296 q349 :); have q403 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q399 q402
     (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q253 q278) :); have q1039 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1036 q281 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q253 q278) q217 q198 q392
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q25 q26 q169 _ q8 q9 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q8) q146 q195) q346 q147 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q24
     (@Real.exp_pos _) q144) q312 q1037 q1038 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper Real.log_one (@Real.log_exp _) q534 :); have q1040 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q773 q1039 q280 :);
     have q1041 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q532 q533 q534 q536 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q346 q392 q570 q765 q1040 :);
     have q1042 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q416 _ q434 _ q418 q280 q1041 :); have q1043 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q405 q415 q1042 :);
     have q1132 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1043 q1131 :); have q1133 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q403 q1132 :); have q1134 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q394 q1133 :);
     have q1135 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q350 q1134 :); have q1136 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q238 q1135 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1136 :)
   exact Classical.byContradiction q1137)

set_option maxHeartbeats 4000000 in
lemma T_coarse {l : ℕ} (hl : 2^l ≠ A.u.D) :
    A.u.L ^ 100 ≤ A.T l ∧ (A.T l : ℝ) ≤ 2 * A.u.L ^ 100 := by
  rw [T, if_neg hl]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ParamV.L A.u ^ 100
   let q3 := A.u.base
   let q4 := Real.log (Nat.cast (Param.r q3))
   let q5 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q4
   let q6 := q5 ^ 100
   let q7 := -q6
   let q8 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q7
   have q9 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q8 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q6)
   let q10 : ℝ := Int.cast ⌊q7⌋
   let q11 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q10
   let q12 := -q10
   let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q12
   let q14 := max q12 0
   let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q14
   let q16 := q13 + q15
   let q17 := q11 + q16
   have q18 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q9
   have q19 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q18
   have q20 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7)
   have q21 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _))) q19 q20
   have q22 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q10)
   let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q6
   let q24 := q23 + q8
   have q25 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q24 _ q22
   have q26 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q25
   have q27 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q12)
   let q28 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q10
   have q29 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ q27
   have q30 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q24 _ q29
   have q31 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q12
   have q32 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q26 q30 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q31)
   have q33 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q21 q32
   let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q12
   let q35 := q34 + q15
   have q36 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q35 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q10)
   have q37 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q24 _ q36
   have q38 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q11 + q35) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q8 _ q23 q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q7))
   have q39 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q37 q38 (OAI.NumberTheory.HeckeWeil.Money.DB.floorA q7)
   have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q11 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q15 _ q13 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q14))
   let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q7
   let q42 := q23 + q41
   have q43 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ q40
   have q44 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q17 _ _ q12 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q16 q35 q11 q12 q27)) q43
     (OAI.NumberTheory.HeckeWeil.Money.DB.maxA q12 0)
   have q45 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.L A.u) 100
   have q46 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
   have q47 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q4 _)) q46
   have q48 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q5 99
   have q49 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q47 q48
   have q50 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q4 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q45 q49
   have q51 := OAI.NumberTheory.HeckeWeil.Money.Translate.nceil q2
   have q52 := OAI.NumberTheory.HeckeWeil.Money.Translate.zceil q2
   have q53 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q50
   have q54 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ q53
   have q55 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q54
   have q56 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q52 q55
   have q57 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q56 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0)
   have q58 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q51 q57
   have q59 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q50 q58
   have q66 := fun (q1 : ¬q2 ≤ Nat.cast ⌈q2⌉₊) => have q60 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q59 q1 :); have q61 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q60 :);
     have q62 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q43 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q42 _ q17 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q23 _ q41 q6
     (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q6))) q61 :); have q63 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q44 q62 :); have q64 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q39 q63 :);
     have q65 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q33 q64 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q65 :)
   have q68 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q69 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q70 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q69 2
   let q74 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q6
   let q75 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q74
   let q76 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q6
   let q79 := q10 + 1
   have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q6
   have q85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11362 1) _ q84
   let q86 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q7
   let q87 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q10
   let q88 := q86 + q87
   have q89 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q88 _ q85
   let q90 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q12
   let q91 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q14
   let q92 := q90 + q91
   let q93 := OAI.NumberTheory.HeckeWeil.Money.scale 4431 q74
   let q94 := q93 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q95 := q92 + q94
   have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q95 _ q89
   have q97 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q96
   let q98 := OAI.NumberTheory.HeckeWeil.Money.scale 11362 1 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q6
   have q99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q98 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q86 _ q87 q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q7))
   have q100 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q95 _ q99
   let q102 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q7
   have q103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q98 + (q102 + q87)) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ q92 q94 q12 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ q90 q91 q12
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q12)))
   let q104 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q12
   let q105 := q104 + q91
   let q106 := q105 + q94
   have q107 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q106 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ _ q98 q10 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ q87 q102 q10
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q10)))
   have q108 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q107
   let q112 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q6
   let q113 := OAI.NumberTheory.HeckeWeil.Money.scale 11362 1 + q112
   let q114 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q10
   let q115 := q102 + q114
   let q116 := q113 + q115
   have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4431 q94 _ q105 q74 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4431 q93 _ _ q74
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4431 4431 q74)))
   let q118 := q116 + q106
   let q119 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q74 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q120 := OAI.NumberTheory.HeckeWeil.Money.payScale 4431 1 q118 (q116 + (q105 + q119)) q74 q117
   have q122 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ q105 q119 q14 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ q91 q104 q14
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q14)))
   have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q12
   let q124 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q14
   have q125 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q124 _ q123
   have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q119 _ q125
   have q127 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ q126
   have q132 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q7
   have q133 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q114 _ q132
   have q134 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q113 _ q133
   let q135 := q90 + q124
   let q136 := q135 + q119
   have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q136 _ q134
   have q138 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q10
   have q139 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q86 _ q138
   have q140 := OAI.NumberTheory.HeckeWeil.Money.payRight 8862 (q86 + q114) q88 q113 q10 q139
   have q141 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q136 _ q140
   have q142 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 11362 8862 1
   have q143 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q112 _ q142
   have q144 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q88 _ q143
   have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q136 _ q144
   have q146 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q141 q145
   have q148 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4431 4431 q74
   have q149 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q148
   have q150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q135 _ q149
   let q151 := OAI.NumberTheory.HeckeWeil.Money.scale 20224 1 + q112 + q88
   have q152 := OAI.NumberTheory.HeckeWeil.Money.payRight 4431 (q135 + q94) q136 q151 q74 q150
   have q153 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q151 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4431 q135 _ q94 q14 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4431 q124 _ q90 q14
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4431 q14)))
   have q156 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13293 6931 1
   have q157 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q112 _ q156
   have q158 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q88 _ q157
   let q159 := q90 + OAI.NumberTheory.HeckeWeil.Money.scale 4431 q14
   let q160 := q159 + q94
   have q161 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q160 _ q158
   let q162 := OAI.NumberTheory.HeckeWeil.Money.scale 13293 1 + q112 + q88
   let q163 := q162 + q160
   have q164 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q163 (q151 + q160) 1 q161
   have q165 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q162 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q94 _ q159 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q93 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
   let q166 := q93 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q167 := q159 + q166
   have q168 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q163 (q162 + q167) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q165
   have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 4431 1
   have q171 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q112 _ q170
   have q172 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q88 _ q171
   have q173 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q167 _ q172
   have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q166 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4431 _ q91 q90 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4431 4431 q14))
   let q175 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 1 + q112 + q88
   have q176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q175 _ q174
   have q178 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q93 _ q178
   have q180 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q92 _ q179
   have q181 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q175 _ q180
   have q182 := OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 (q175 + q95) (q175 + (q92 + q166)) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q181
   have q183 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 2500 1
   have q184 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q112 _ q183
   have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q88 _ q184
   have q186 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q95 _ q185
   have q194 := fun (q71 : q7 = q7) (q72 : q12 = q12) (q73 : q75 = q76) (q77 : q14 = q12) (q78 : q7 < q79) (q80 : q74 < q14) (q81 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q82 : 1 ≤ q14) => have q101 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q97 q100 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q71) :);
     have q109 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q72 :); have q110 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q103 q108 q109 :); have q111 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q101 q110 :);
     have q121 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 2 _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ _ q106 q6
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ q98 _ q6 q85))) q120 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q73) :); have q128 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q77 :);
     have q129 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q122 q127 q128 :); have q130 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q121 q129 :); have q131 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q111 q130 :);
     have q147 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q137 q146 q78 :); have q154 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q152 q153 q80 :);
     have q155 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q147 q154 :); have q169 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q164 q168 q81 :);
     have q177 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q173 q176 q82 :); have q192 := (fun (q83 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
     have q187 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q182 q186 q83 :); have q188 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q177 q187 :); have q189 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q169 q188 :);
     have q190 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q155 q189 :); have q191 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q131 q190 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q191 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q192 :)
   have q195 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 1 0 q6
   have q202 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q6) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q7)
   let q203 := q11 + q13
   have q204 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q203 _ q202
   have q205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q203 _ q9
   have q206 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q205
   have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q13 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q10)
   have q209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q24 _ q208
   have q210 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q209
   have q211 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q12)
   let q212 := q28 + q34
   have q213 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 (q28 + q13) q212 q24 q12 q211
   have q221 := fun (q196 : q7 = q7) (q197 : q12 = q12) (q198 : 0 ≤ q6) (q199 : q10 ≤ q7) => have q201 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q196 :);
     have q207 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q204 q206 q201 :); have q214 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q210 q213 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q197) :);
     have q215 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q207 q214 :); have q219 := (fun (q200 : q12 < 0) => have q216 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q10 q7
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q212 _ q10 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q11 q28 q34 q10 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q10)))
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q7 q202) q199) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q12 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q203 _ _ q12
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q13 q34 q11 q12 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q12))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q200) :); have q217 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q24 _ q212 q6 q9) q198) q216 :);
     have q218 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q215 q217 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q218 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q219 :)
   have q222 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q221 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) q31 (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q5 50) (OAI.NumberTheory.HeckeWeil.Money.DB.floorA q7)
   have q223 := OAI.NumberTheory.HeckeWeil.Money.DB.maxL _ _ q222
   have q226 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ q58
   have q227 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q6
   have q228 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn q227 (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q5 50)
   have q233 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
   have q234 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have q235 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q236 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
   have q237 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q236 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) q46) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q238 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q234 q237
   have q239 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q238 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
   have q240 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q233 q239
   have q241 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q240
   let q242 : ℝ := Nat.cast q3.t
   have q243 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q242
   have q244 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q241 q243
   have q245 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q244 (Param.t_big q3)
   have q246 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q245
   let q249 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q242)
   let q250 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q242
   have q253 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q250
   have q254 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q249) _ q253
   have q255 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ q254
   have q256 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q249
   have q257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q250) _ q256
   have q258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ q257
   have q264 := fun (q248 : q249 = q250) (q251 : q249 ≤ q4) => have q259 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q255 q258 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q248) :); have q262 := (fun (q252 : q4 < q250) =>
     have q260 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q249 q4 q258 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)) q251)
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q4 q250 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)) q255 q252) :);
     have q261 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q259 q260 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q261 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q262 :)
   have q265 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q242 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q266 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   have q267 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q265 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q266)
   have q268 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q242 q266
   have q269 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r q3))
   have q270 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q3.t
   have q271 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q270 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q242 q242 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q243))
   have q272 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q269 q271
   have q273 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q272 (Param.r_eq q3)
   have q274 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q268 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q273)
   have q275 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q264 q267 q274
   have q279 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q4
   have q284 := fun (q277 : q5 ≤ 0) => have q282 := (fun (q278 : 0 < q4) => have q280 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q279 q278 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q280 q277 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q282 :)
   let q286 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q5
   let q287 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q4
   let q290 := Real.log q74
   let q293 := Real.log q6
   let q299 := Real.log q242
   let q313 := Real.log q5
   have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q313
   let q317 := Real.log q4
   let q318 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q317
   have q319 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q318 _ q316
   let q320 := OAI.NumberTheory.HeckeWeil.Money.scale 409600 q293
   let q321 := OAI.NumberTheory.HeckeWeil.Money.scale 409600 q290
   let q322 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + (q320 + q321)
   have q323 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q322 _ q319
   let q324 := Real.log q250
   let q325 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q324
   let q326 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q299
   let q327 := q325 + q326
   let q328 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q327
   let q329 := q328 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
   have q330 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q329 _ q323
   let q331 := OAI.NumberTheory.HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q6
   let q332 := OAI.NumberTheory.HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 1 + q331
   let q333 := OAI.NumberTheory.HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q7
   let q334 := OAI.NumberTheory.HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q10
   let q335 := OAI.NumberTheory.HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q12
   let q336 := q334 + q335
   let q337 := q333 + q336
   let q338 := q332 + q337
   let q339 := OAI.NumberTheory.HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q14
   let q340 := OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 q74
   let q341 := q339 + q340
   let q342 := q341 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 272539600 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log 1)))
   let q343 := q338 + q342
   have q344 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q343 _ q330
   let q345 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q313
   let q346 := q318 + q345
   let q347 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q313
   let q348 := q318 + q347
   let q349 := q348 + q322
   have q350 := OAI.NumberTheory.HeckeWeil.Money.payScale 409600 100 (q343 + (q346 + q322 + q329)) (q343 + (q349 + q329)) q313 q344
   have q351 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600 q320 _ q321 q293 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600 409600 q293))
   have q352 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q346 _ q351
   have q353 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q329 _ q352
   have q354 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q343 _ q353
   have q356 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q342 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q332 _ q337 q6
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q331 _ _ q6
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q6)))
   let q357 := OAI.NumberTheory.HeckeWeil.Money.scale 819200 q293 + q321
   let q358 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q357
   let q359 := q346 + q358
   let q360 := q359 + q329
   have q361 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q360 _ q356
   have q362 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q361
   have q363 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q7
   have q364 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q336 _ q363
   let q365 := OAI.NumberTheory.HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1638400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000527338204 q6
   have q366 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q365 _ q364
   have q367 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q342 _ q366
   have q368 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q360 _ q367
   have q371 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q12
   have q372 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q334 _ q371
   let q373 := OAI.NumberTheory.HeckeWeil.Money.scale 1638400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000527338204 q7
   have q374 := OAI.NumberTheory.HeckeWeil.Money.payRight 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 (q334 + q104) q336 q373 q12 q372
   have q375 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q365 _ q374
   have q376 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q342 _ q375
   have q377 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q360 _ q376
   have q378 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q365 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 _ _ q373 q10
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q114 q334 q104 q10
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q10)))
   have q379 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q342 _ q378
   have q380 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q360 _ q379
   have q381 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q380
   have q384 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q6
   have q385 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 1) _ q384
   let q386 := q114 + q104
   let q387 := q373 + q386
   have q388 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q387 _ q385
   have q389 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q342 _ q388
   have q390 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q360 _ q389
   let q391 := q332 + q387
   let q392 := q391 + q342 + q360
   have q393 := OAI.NumberTheory.HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 2 q392 (q365 + q387 + q342 + q360) q6 q390
   have q394 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 272539600 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log 1))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 q340 _ q339 q74
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 q74))
   have q395 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q391 _ q394
   have q396 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q360 _ q395
   let q397 := OAI.NumberTheory.HeckeWeil.Money.scale 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q74
   let q398 := q339 + q397
   let q399 := q398 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 272539600 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log 1)))
   let q400 := q391 + q399 + q360
   have q401 := OAI.NumberTheory.HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 1 q392 q400 q74 q396
   have q403 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q399 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q332 q387 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q331 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   have q404 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q360 _ q403
   let q405 := OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 1 + q331
   let q406 := q405 + q387
   let q407 := q406 + q399
   let q408 := q407 + q360
   have q409 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q408 q400 1 q404
   have q410 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q411 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 272539600 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
     (Real.log 1)) _ q410
   have q412 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q398 _ q411
   have q413 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q406 _ q412
   have q414 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q360 _ q413
   have q415 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 1 q408 (q406 + (q398 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 272539600 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log 1)))) + q360)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q414
   have q420 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q421 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q420
   have q422 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q328 _ q421
   have q423 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q359 _ q422
   have q424 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q407 _ q423
   have q426 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 81510400 (Real.log 1)
   have q427 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 272539600 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q426
   have q428 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q427
   have q429 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q398 _ q428
   have q430 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q406 _ q429
   have q431 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q359 + (q328 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q430
   have q433 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q434 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q433
   have q435 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q434
   have q436 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q328 _ q435
   have q437 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q359 _ q436
   let q438 := q406 + (q398 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 272539600 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 163430400 (Real.log 1))))
   have q439 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q438 _ q437
   let q440 := q328 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
   have q441 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 1 (q438 + (q359 + q440)) (q438 + (q359 + (q328 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q439
   have q442 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
   have q443 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q442
   have q444 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q443
   have q445 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q328 _ q444
   have q446 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q359 _ q445
   have q447 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q438 _ q446
   have q448 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q441 q447
   have q449 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   have q450 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q357 _ q449
   have q451 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q346 _ q450
   have q452 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q440 _ q451
   have q453 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q438 _ q452
   have q457 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 190619600 81920000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q458 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122470400 (Real.log 1)) _ q457
   have q459 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q458
   have q460 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q398 _ q459
   have q461 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q406 _ q460
   let q462 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q357
   let q463 := q346 + q462
   let q464 := q463 + q440
   have q465 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q464 _ q461
   let q466 := q406 + (q398 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 190619600 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122470400 (Real.log 1))))
   have q467 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (q466 + q464) (q406 + (q398 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 272539600 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122470400 (Real.log 1)))) + q464) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q465
   have q468 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 122470400 40960000 (Real.log 1)
   have q469 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 272539600 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q468
   have q470 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q469
   have q471 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q398 _ q470
   have q472 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q406 _ q471
   have q473 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q464 _ q472
   have q474 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q467 q473
   have q475 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q442
   have q476 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q475
   have q477 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q328 _ q476
   have q478 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q463 _ q477
   have q479 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q466 _ q478
   have q481 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q14
   have q482 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q397 _ q481
   have q483 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 190619600 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122470400 (Real.log 1))) _ q482
   have q484 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q406 _ q483
   let q485 := q328 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
   let q486 := q463 + q485
   have q487 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q486 _ q484
   let q488 := q124 + q397
   let q489 := q488 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 190619600 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122470400 (Real.log 1)))
   have q490 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q489 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q387 _ q405 q12
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q386 _ q373 q12
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q104 q335 q114 q12 q371)))
   have q491 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q486 _ q490
   have q494 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q317
   have q495 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q345 _ q494
   have q496 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q462 _ q495
   have q497 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q485 _ q496
   let q498 := q405 + (q373 + (q114 + q335))
   let q499 := q498 + q489
   have q500 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q499 _ q497
   have q501 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q485 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q358 q462 _ _ q450))) q500
   let q502 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q317
   have q503 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q502 _ q316
   have q504 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q358 _ q503
   have q505 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q485 _ q504
   have q506 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q499 _ q505
   have q512 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 190210000 409600 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q513 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122470400 (Real.log 1)) _ q512
   have q514 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q513
   have q515 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q488 _ q514
   have q516 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q498 _ q515
   let q517 := q502 + q347
   have q518 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q517 + q322 + q485) _ q516
   have q519 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q518 (@OAI.NumberTheory.HeckeWeil.Money.payRight 409600 _ _ q499 q293 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600 _ _ q485 q293
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 409600 q322 q358 q517 q293 q351)))
   have q520 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 409600 q321 _ q320 q290 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600 409600 q290))
   have q521 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q517 _ q520
   have q522 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q485 _ q521
   let q523 := q488 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 190210000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122470400 (Real.log 1)))
   let q524 := q498 + q523
   have q525 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q524 _ q522
   have q527 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q528 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q299
   have q529 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q325 + q528) _ q527
   have q530 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q529
   let q531 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + (q320 + OAI.NumberTheory.HeckeWeil.Money.scale 819200 q290)
   let q532 := q517 + q531
   have q533 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q532 _ q530
   have q534 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q524 _ q533
   have q535 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q299
   have q536 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q325 _ q535
   have q537 := OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 (q325 + q528) q327 (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) q299 q536
   have q538 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q537
   have q539 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q532 _ q538
   have q540 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q524 _ q539
   have q541 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q534 q540
   have q542 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q324
   have q543 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q528 _ q542
   have q544 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q543
   have q545 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q544
   have q546 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q532 _ q545
   have q547 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q524 _ q546
   let q551 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q324
   let q552 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q551 + q528)
   let q553 := q532 + (q552 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q554 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q553 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 _ q498 q523 q7
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 _ _ q405 q7
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q333 q373 _ q7 q363)))
   have q555 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q10
   have q556 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q335 _ q555
   have q557 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q333 _ q556
   have q558 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q405 _ q557
   have q559 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q523 _ q558
   have q560 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q553 _ q559
   have q561 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q523 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 q405 _ q337 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 _ _ q331 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 _)))
   have q562 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q553 _ q561
   have q563 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q560 q562
   have q565 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 q74
   have q566 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ q565
   have q567 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 190210000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122470400 (Real.log 1))) _ q566
   let q568 := OAI.NumberTheory.HeckeWeil.Money.scale 1228800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000527338204 1 + q331 + q337
   have q569 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q568 _ q567
   have q570 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q553 _ q569
   have q571 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 190210000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122470400 (Real.log 1))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 q124 _ q340 q14
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 q14))
   have q572 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q568 _ q571
   have q573 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q553 _ q572
   have q575 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1228800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000395503653 131834551 1
   have q576 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q331 _ q575
   have q577 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q337 _ q576
   let q578 := OAI.NumberTheory.HeckeWeil.Money.scale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 q14 + q340
   let q579 := q578 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 190210000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122470400 (Real.log 1)))
   have q580 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q579 _ q577
   have q581 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q553 _ q580
   let q582 := OAI.NumberTheory.HeckeWeil.Money.scale 1228800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000395503653 1 + q331 + q337
   let q583 := q582 + q579
   let q584 := q583 + q553
   have q585 := OAI.NumberTheory.HeckeWeil.Money.payScale 19021 6931 q584 (q568 + q579 + q553) 1 q581
   have q586 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 190210000 190210000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q587 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 122470400 (Real.log 1)) _ q586
   have q588 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q587
   have q589 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q578 _ q588
   have q590 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q582 _ q589
   have q591 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q553 _ q590
   have q592 := OAI.NumberTheory.HeckeWeil.Money.payScale 19021 10000 q584 (q582 + (q578 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 380420000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122470400 (Real.log 1)))) + q553) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q591
   have q597 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q433
   have q598 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q597
   have q599 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q552 _ q598
   have q600 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q532 _ q599
   have q601 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q583 _ q600
   have q602 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 4096 q584 (q583 + (q532 + (q552 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q601
   have q604 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q551 _ q535
   have q605 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q604
   have q606 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q605
   have q607 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q532 _ q606
   have q608 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q583 _ q607
   have q610 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q579 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 q332 _ q337 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 _ _ q331 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 819200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263669102 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 _)))
   let q611 := q532 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q551 + q326) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q612 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q611 _ q610
   have q613 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 190210000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122470400 (Real.log 1))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 _ q339 q340 q14
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 q14))
   have q614 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q338 _ q613
   have q615 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q611 _ q614
   have q619 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q326 _ q542
   have q620 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q619
   have q621 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q620
   have q622 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q532 _ q621
   let q623 := q338 + (q341 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 190210000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122470400 (Real.log 1))))
   have q624 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q623 _ q622
   have q625 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q347 _ q494
   have q626 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q531 _ q625
   let q627 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q327 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
   have q628 := OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q532 (q348 + q531) q627 q317 q626
   have q629 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q623 _ q628
   let q631 := q349 + q627
   have q632 := OAI.NumberTheory.HeckeWeil.Money.payScale 409600 1 (q623 + q631) (q338 + (q341 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 190619600 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 122470400 (Real.log 1)))) + q631) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600 q623 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 409600 _ _ q338 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 409600 _ _ q341 _ q514)))
   have q633 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 122470400 409600 (Real.log 1)
   have q634 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 190619600 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q633
   have q635 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q634
   have q636 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q341 _ q635
   have q637 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q338 _ q636
   have q638 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q631 _ q637
   have q639 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q632 q638
   have q641 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 40960000 (Real.log 1)
   have q642 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 190619600 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q641
   have q643 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q642
   have q644 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q341 _ q643
   have q645 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q338 _ q644
   have q646 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q631 _ q645
   have q647 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log 1)) _ q457
   have q648 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q647
   have q649 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q341 _ q648
   have q650 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q338 _ q649
   have q651 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q631 _ q650
   have q652 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (q338 + (q341 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 190619600 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log 1)))) + q631) (q343 + q631) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q651
   have q653 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q327 _ q527
   have q654 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q653
   have q655 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q349 _ q654
   have q656 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q343 _ q655
   have q657 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q652 q656
   have q666 := fun (q285 : q286 = q287 → q249 = q250 → 0 < q5 → q4 ≤ q249 → 0 < q250) (q288 : Real.log 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q289 : q290 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q291 : q250 ≤ q4) (q292 : q290 = Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q293) (q294 : q14 = q12) (q295 : q4 ≤ q249) (q296 : 1 ≤ q14) (q297 : q249 = q250) (q298 : Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q299) (q300 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q301 : Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q302 : Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
     (q303 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q304 : Real.log 1 = 0) (q305 : q74 < q14) (q306 : Real.log (Real.exp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q307 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q308 : q75 = q76) (q309 : q12 = q12) (q310 : q7 < q79) (q311 : q7 = q7) (q312 : q293 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q313) (q314 : q286 = q287) => have q355 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q350 q354
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq q293 _ q312) :); have q369 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q362 q368 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q311) :);
     have q370 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q355 q369 :); have q382 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q309 :); have q383 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q377 q381 q382 :);
     have q402 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q393 q401 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q308) :); have q416 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q409 q415
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q307) :); have q417 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q402 q416 :); have q418 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q383 q417 :);
     have q419 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q370 q418 :); have q425 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q414 q424 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q306) :);
     have q432 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 81510400 _) q431 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q304) :);
     have q454 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q448 q453 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q302) :); have q455 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q432 q454 :);
     have q456 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q425 q455 :); have q480 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q474 q479 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q301) :);
     have q492 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q294 :); have q493 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q487 q491 q492 :); have q526 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q519 q525
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq q290 _ q292) :); have q564 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q554 q563 q310 :); have q574 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q570 q573 q305 :);
     have q593 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q585 q592 q303 :); have q594 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q574 q593 :); have q595 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q564 q594 :);
     have q603 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 10000 19021 q584 _ _ q591) q602 q300 :); have q609 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q583 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q532 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q552 _ q421))) q608 q298 :);
     have q616 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q612 q615 q296 :); have q617 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q609 q616 :); have q618 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q603 q617 :);
     have q640 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 409600 _ _ q623 q290 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600 q349 _ q627 q290
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 409600 q322 q531 q348 q290 q520))) q639 q289 :); have q658 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q646 q657 q288 :);
     have q659 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q640 q658 :); have q664 := (fun (q315 : 0 < q5) => have q507 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q501 q506 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q313 _
     (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ q4 q315)) :); have q508 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q493 q507 :); have q509 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q480 q508 :);
     have q510 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q456 q509 :); have q511 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q419 q510 :); have q548 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _
     (q285 q314 q297 q315 q295) :); have q549 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q541 q547 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q548) :); have q550 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q526 q549 :);
     have q596 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q550 q595 :); have q630 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q624 q629 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q250 q324
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q250) _ q4 q317 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) (q285 q314 q297 q315 q295) q291) :); have q660 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q630 q659 :);
     have q661 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q618 q660 :); have q662 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q596 q661 :); have q663 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q511 q662 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q663 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q664 :)
   let q672 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q5
   let q673 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q250
   let q674 := q673 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q249
   let q675 := q287 + q672 + q674
   have q676 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q675 (q287 + q286 + q674) q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q286 q287 q5
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q5)))
   let q677 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q4 + q672
   have q678 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q675 (q677 + q674) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q674 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q287 _ q672 q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q4)))
   have q682 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q249
   have q683 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q673 _ q682
   have q684 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q677 _ q683
   have q685 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q250
   let q686 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q249
   have q687 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q686 _ q685
   have q688 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q677 _ q687
   let q691 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q250 + q686
   have q692 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q677 + q691)
   have q693 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q4) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q5)
   have q694 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q691 _ q693
   have q702 := fun (q667 : q286 = q287) (q668 : q249 = q250) (q669 : 0 < q5) (q670 : q4 ≤ q249) => have q679 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q667 :);
     have q680 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q676 q678 q679 :); have q681 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q668 :);
     have q689 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q684 q688 q681 :); have q690 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q680 q689 :);
     have q695 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q692 q694 q669 :); have q696 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q4
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q287 _ q286 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q4))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q674 _ q249 q683) q670 :); have q700 := (fun (q671 : q250 ≤ 0) =>
     have q697 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 100 _ _ _ q250 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q691 _ q250 q687)
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) q671) q696 :); have q698 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q695 q697 :); have q699 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q690 q698 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q699 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q700 :)
   have q703 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q702
   have q704 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q74
   have q705 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) 1
   have q712 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q76 q41 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6))
   have q713 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q712
   have q714 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q713
   have q715 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q41 _ q76 q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q7))
   have q716 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q715
   have q718 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q12)
   have q719 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 (q104 + q15) q16 q11 q12 q718
   let q720 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q7
   let q721 := q76 + q720
   let q722 := OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q721
   have q723 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q722 _ q719
   have q724 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q104 + q15) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q10)
   have q725 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q722 _ q724
   have q726 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q725
   have q729 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q722 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q114 q14 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q124 q15 q104 q14
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q14)))
   let q734 := q13 + q124
   have q735 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q734 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q10)
   let q736 := q76 + q41
   let q737 := OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q736
   have q738 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q737 _ q735
   have q739 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q736 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 1)
   have q740 := OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q737 (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + q736) (q11 + q734) 1 q739
   have q741 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q738 q740
   have q743 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q13 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q14)
   have q744 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q11 _ q743
   have q745 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 (q11 + q734) q17 q737 q14 q744
   have q752 := fun (q706 : q7 = q7) (q707 : q12 = q12) (q708 : q14 = q12) (q709 : q7 < q79) (q710 : 1 ≤ q14) => have q717 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q714 q716
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q706) :); have q727 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q707 :); have q728 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q723 q726 q727 :);
     have q730 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q708 :); have q731 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q729 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q722 q12
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q114 q12 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q104 q13 q124 q12 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q12)))) q730 :);
     have q732 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q728 q731 :); have q733 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q717 q732 :); have q742 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q722 _ q7 q715) q741 q709 :); have q746 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q740 q745 q710 :); have q750 := (fun (q711 : q6 ≤ 0) =>
     have q747 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q746 (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q6 _ q713 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q711) :);
     have q748 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q742 q747 :); have q749 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q733 q748 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q749 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q750 :)
   have q762 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q720 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q6)
   have q763 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ q762
   let q764 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q14
   let q765 := q764 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q74
   let q766 := q212 + q765
   have q767 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q766 _ q763
   have q768 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q767
   let q769 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q6
   have q770 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q769 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q7)
   have q771 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ q770
   have q772 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q766 _ q771
   let q774 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q7
   let q775 := OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + (q769 + q774)
   have q776 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q775 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q212 q765 q12 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q104 q34 q28 q12
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q12)))
   have q777 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q775 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q386 _ q765 q10 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q114 q28 q104 q10
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q10)))
   have q778 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q777
   let q781 := OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + (q76 + q774)
   let q782 := q386 + q765
   let q783 := q781 + q782
   have q784 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 q783 (q775 + q782) q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q775 _ q6 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q6
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q76 q769 q774 q6 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q6))))
   have q785 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q781 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q765 _ q386 q74 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q764 q74
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q74)))
   let q786 := OAI.NumberTheory.HeckeWeil.Money.scale 3 q74
   have q787 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q783 (q781 + (q386 + (q764 + q786))) q74 q785
   have q791 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q781 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q386 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q124 q764 q786 q14
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q14)))
   have q792 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q114 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q12)
   let q793 := q124 + q786
   have q794 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q793 _ q792
   have q795 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q781 _ q794
   have q798 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q34 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q10)
   have q799 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q793 _ q798
   let q800 := OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + q721
   have q801 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q800 _ q799
   have q802 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q801 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q800 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q721 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 _)))
   let q805 := OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + q721
   have q806 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q805 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ q793 q212 q74 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q75 q786 q124 q74
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 2 q74)))
   have q807 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q805 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q212 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q124 q764 q75 q14
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q14)))
   let q809 := q212 + (q764 + q75)
   have q810 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q800 + q809) (q805 + q809) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q800 q805 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q721 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 _)))
   have q811 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q800 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q765 q212 q74 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q75 _ q764 q74
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q74)))
   have q818 := fun (q755 : q7 = q7) (q756 : q12 = q12) (q757 : q75 = q76) (q758 : q14 = q12) (q759 : q7 < q79) (q760 : q74 < q14) => have q773 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q768 q772
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q755) :); have q779 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q756 :); have q780 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q776 q778 q779 :);
     have q788 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q784 q787 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q757) :); have q789 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q780 q788 :);
     have q790 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q773 q789 :); have q796 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q758 :); have q797 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q791 q795 q796 :);
     have q803 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q781 _ q7 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q721 _ _ q7
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q720 q774 q76 q7 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q7)))) q802 q759 :); have q804 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q797 q803 :);
     have q808 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q806 q807 q760 :); have q816 := (fun (q761 : OAI.NumberTheory.HeckeWeil.Money.scale 2 1 < q74) =>
     have q812 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q810 q811 q761 :); have q813 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q808 q812 :); have q814 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q804 q813 :);
     have q815 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q790 q814 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q815 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q816 :)
   have q822 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q823 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl
   have q824 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl
   have q825 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q826 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q5 100
   have q827 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q4
   have q831 := fun (q67 : ¬Nat.cast ⌈q2⌉₊ ≤ 2 * q2) => have q224 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ q14 q74 q58
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q2 q6 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q50)) q67 :); have q225 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q224 :);
     have q229 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q228 q225 :); have q230 := (OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q226 q229 :); have q231 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q194
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) q31 q195 q223 (OAI.NumberTheory.HeckeWeil.Money.DB.floorB q7) q225 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower q230 :);
     have q232 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q70 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q231 :); have q247 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q232 q246 :);
     have q276 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) q247 q275 :);
     have q753 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q752 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) q31 q223 (OAI.NumberTheory.HeckeWeil.Money.DB.floorB q7) q230 :);
     have q754 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q227 q753 :); have q819 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q818 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) q31 q195 q223
     (OAI.NumberTheory.HeckeWeil.Money.DB.floorB q7) q225 :); have q820 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q704 _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ q705 q754 q819 :);
     have q821 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q754 :); have q828 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q666 q703 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ q70 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q231) q820 q275 q821 q223 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q268
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q273)) (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q273)) q230 q267 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q242
     (@Real.exp_pos _) q245) q822 q823 q824 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower Real.log_one q225 (@Real.log_exp _) q825 q195 q31 (OAI.NumberTheory.HeckeWeil.Money.DB.floorB q7)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) q826 q827 :); have q829 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q284 q828 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q276 q829 :)
   exact And.intro (Classical.byContradiction q66) (Classical.byContradiction q831))

lemma T_full {l : ℕ} (hl : 2^l = A.u.D) :
    A.u.P ^ (200 * Param.A) ≤ A.T l ∧ (A.T l : ℝ) ≤ 2 * A.u.P ^ (200 * Param.A) := by
  rw [T, if_pos hl]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ParamV.P A.u
   let q3 := q2 ^ (200 * Param.A)
   let q4 : ℝ := Nat.cast ⌈q3⌉₊
   let q5 := q2 ^ 400000
   let q6 := -q5
   let q7 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q6
   have q8 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q7 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q5)
   let q9 : ℝ := Int.cast ⌊q6⌋
   let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q9
   let q11 := -q9
   let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q11
   let q13 := max q11 0
   let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q13
   let q15 := q12 + q14
   let q16 := q10 + q15
   have q17 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q8
   have q18 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q17
   have q19 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q6)
   have q20 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _))) q18 q19
   have q21 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9)
   let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q5
   let q23 := q22 + q7
   have q24 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q21
   have q25 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q24
   have q26 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q14 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q11)
   let q27 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q9
   have q28 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q27 _ q26
   have q29 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q28
   have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q11
   have q31 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q25 q29 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q30)
   have q32 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q20 q31
   let q33 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q11
   let q34 := q33 + q14
   have q35 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q34 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9)
   have q36 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q35
   have q37 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q22 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q6)
   have q38 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q10 + q34) _ q37
   have q39 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q36 q38 (OAI.NumberTheory.HeckeWeil.Money.DB.floorA q6)
   have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q14 _ q12 q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q13))
   let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q6
   let q42 := q22 + q41
   have q43 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ q40
   have q44 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q16 _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q15 q34 q10 q11 q26)) q43
     (OAI.NumberTheory.HeckeWeil.Money.DB.maxA q11 0)
   have q45 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q2 (200 * Param.A)
   have q46 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul 200 Param.A
   have q47 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199
   have q48 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1999
   have q49 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q47 q48
   have q50 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 199 0 1999 0 399999 0 rfl
   have q51 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q49 q50
   have q52 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (Nat.cast 200 * Nat.cast 2000) _ q46 q51
   have q53 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q52
   have q54 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q2 399999
   have q55 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q53 q54
   have q56 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q45 q55
   have q57 := OAI.NumberTheory.HeckeWeil.Money.Translate.nceil q3
   have q58 := OAI.NumberTheory.HeckeWeil.Money.Translate.zceil q3
   have q59 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q56
   have q60 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ q59
   have q61 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q60
   have q62 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q58 q61
   have q63 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q62 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0)
   have q64 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q57 q63
   have q65 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q56 q64
   have q72 := fun (q1 : ¬q3 ≤ q4) => have q66 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q65 q1 :); have q67 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q66 :);
     have q68 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q43 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q42 _ q16 q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q22 _ q41 q5
     (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q5))) q67 :); have q69 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q44 q68 :); have q70 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q39 q69 :);
     have q71 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q32 q70 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q71 :)
   have q74 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q75 := Real.log q2
   let q76 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q75 + (OAI.NumberTheory.HeckeWeil.Money.scale 500 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 500 (Real.log 1))
   let q77 := Real.log q5
   let q78 := OAI.NumberTheory.HeckeWeil.Money.scale 500 q77
   let q79 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q5
   let q80 := Real.log q79
   let q81 := OAI.NumberTheory.HeckeWeil.Money.scale 500 q80
   let q82 := q2 ^ 200000000
   let q83 := Real.log q82
   let q84 := q78 + (q81 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q83)
   let q85 := OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q75
   let q86 := q85 + (OAI.NumberTheory.HeckeWeil.Money.scale 500 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 500 (Real.log 1))
   have q87 := OAI.NumberTheory.HeckeWeil.Money.payScale 500 400000 (q76 + q84) (q86 + q84) q75 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200000000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200000000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 200000000 _)))
   have q88 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q2 400000
   have q89 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q87 (@OAI.NumberTheory.HeckeWeil.Money.payRight 500 q84 _ q76 q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 500 q78 _ _ q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 500 500 q77))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q88)
   have q90 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q81 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q83)
   have q91 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1000 q77) _ q90
   have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q76 _ q91
   let q93 := q81 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q83
   let q94 := OAI.NumberTheory.HeckeWeil.Money.scale 1000 q77 + q93
   have q95 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 200000000 (q76 + q94) (q86 + q94) q75 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200000000 q76 q86 _ q75 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200000000 _ q85 _ q75
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 200000000 q75)))
   have q96 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q2 200000000
   have q97 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q96
   have q98 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q92 q95 q97
   have q99 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 499 (Real.log 1)
   have q100 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 500 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q99
   have q101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q85 _ q100
   have q102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q94 _ q101
   have q103 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ Real.log_one
   have q104 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q102 (@OAI.NumberTheory.HeckeWeil.Money.payZero 499 _) q103
   have q105 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q98 q104
   have q106 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q89 q105
   have q107 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 500 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q108 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1)) _ q107
   have q109 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q85 _ q108
   let q110 := q78 + q93
   have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q110 _ q109
   have q112 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q111 (@OAI.NumberTheory.HeckeWeil.Money.payRight 500 q110 q94 _ q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 500 q78 _ q93 q77
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 500 500 q77)))
   have q113 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 500 500 q80
   have q114 := OAI.NumberTheory.HeckeWeil.Money.payLeft 500 q81 (OAI.NumberTheory.HeckeWeil.Money.scale 1000 q80) (OAI.NumberTheory.HeckeWeil.Money.scale 0 q83) q80 q113
   have q115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q78 _ q114
   have q116 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q85 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1))) _ q115
   have q117 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q5
   let q122 := q9 + 1
   have q125 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)
   let q126 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q5
   let q127 := q126 + q41
   let q128 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q5
   let q129 := q128 + q41
   have q130 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q127 q129 (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) q5 q125
   have q131 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q130
   have q132 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q131
   have q133 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q128 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)
   have q134 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ q133
   have q135 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q134
   have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q14 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q11)
   have q138 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q137
   let q139 := q128 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q6
   let q140 := OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q139
   have q141 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q140 _ q138
   let q142 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q11
   have q143 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q142 + q14) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q9)
   have q144 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q140 _ q143
   have q145 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q144
   have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q142 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q13)
   let q149 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q9
   have q150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q149 _ q148
   have q151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q140 _ q150
   let q156 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q13
   let q157 := q12 + q156
   have q158 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q157 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q9)
   have q159 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q129) _ q158
   have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q129 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 1)
   have q161 := OAI.NumberTheory.HeckeWeil.Money.payLeft 1 (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q129) (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + q129) (q10 + q157) 1 q160
   have q162 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q159 q161
   have q170 := fun (q118 : q6 = q6) (q119 : q11 = q11) (q120 : q13 = q11) (q121 : q6 < q122) (q123 : 1 ≤ q13) => have q136 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q132 q135
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q118) :); have q146 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q119 :); have q147 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q141 q145 q146 :);
     have q152 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q120 :); have q153 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q151 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q140 q11
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q149 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q142 q12 _ q11 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q11)))) q152 :);
     have q154 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q147 q153 :); have q155 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q136 q154 :); have q163 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q140 _ q6 q134) q162 q121 :); have q164 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q161 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q16 _ q13
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q157 q15 q10 q13 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q156 q14 q12 q13 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q13)))) q123 :); have q168 := (fun (q124 : q5 ≤ 0) =>
     have q165 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q164 (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q5 _ q131 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q124) :);
     have q166 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q163 q165 :); have q167 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q155 q166 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q167 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q168 :)
   have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q12 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9)
   have q177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q176
   have q178 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q177
   have q179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q27 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q11)
   let q180 := q27 + q33
   have q181 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 (q27 + q12) q180 q23 q11 q179
   have q184 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q33 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9)
   have q185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q126 + q7) _ q184
   have q186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q126 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q6)
   have q187 := OAI.NumberTheory.HeckeWeil.Money.payLeft 1 (q126 + q7) q127 (q10 + q33) q6 q186
   have q189 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q11)
   have q190 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 (q10 + q12) (q10 + q33) q127 q11 q189
   have q191 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q127 + (q10 + q12))
   have q198 := fun (q171 : q6 = q6) (q172 : q11 = q11) (q173 : 0 ≤ q5) (q174 : q9 ≤ q6) => have q182 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q178 q181 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q172) :);
     have q183 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q6 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q127 _ q6 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q7 q41 q126 q6
     (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q6))) (@OAI.NumberTheory.HeckeWeil.Money.payNeg 1 _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q23 _ _ q5 q8)) (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q6 q6 q171)) q182 :);
     have q188 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q185 q187 q174 :); have q196 := (fun (q175 : q11 < 0) => have q192 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q190 q191 q175 :);
     have q193 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q188 q192 :); have q194 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _)
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q23 _ q180 q5 q8) q173) q193 :); have q195 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q183 q194 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q195 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q196 :)
   have q199 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q2 200000
   have q200 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q198 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q6) q30 q199 (OAI.NumberTheory.HeckeWeil.Money.DB.floorA q6)
   have q201 := OAI.NumberTheory.HeckeWeil.Money.DB.maxL _ _ q200
   have q202 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn q117 q199
   have q211 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 500 (Real.log 1)
   have q212 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 500 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q211
   have q213 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q85 _ q212
   have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q110 _ q213
   have q215 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 500 1 _ _ _ q111) q214
   have q216 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q79
   have q217 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) 1
   let q221 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q79
   have q226 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q6) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q5)
   have q227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ q226
   let q228 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q13
   let q229 := q228 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q79
   let q230 := q180 + q229
   have q231 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q230 _ q227
   have q232 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q231
   have q233 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q5) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q6)
   have q234 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ q233
   have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q230 _ q234
   let q237 := OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q5 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q6)
   have q238 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q237 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q180 q229 q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q142 q33 q27 q11
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q11)))
   have q239 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q142 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q9)
   let q240 := q149 + q142
   have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q240 (q27 + q142) q229 q9 q239
   have q242 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q237 _ q241
   have q243 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q242
   let q246 := OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + (q128 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q6)
   let q247 := q240 + q229
   let q248 := q246 + q247
   have q249 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 q248 (q237 + q247) q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q237 _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q5
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q128 _ _ q5 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q5))))
   have q250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q246 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q229 _ q240 q79 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q228 q79
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q79)))
   let q251 := OAI.NumberTheory.HeckeWeil.Money.scale 3 q79
   have q252 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q248 (q246 + (q240 + (q228 + q251))) q79 q250
   have q256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q246 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q240 q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q156 q228 q251 q13
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q13)))
   have q257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q149 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q11)
   let q258 := q156 + q251
   have q259 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ q257
   have q260 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q246 _ q259
   have q263 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q33 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q9)
   have q264 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ q263
   let q265 := OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + q139
   have q266 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q265 _ q264
   have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q139 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 1)
   have q268 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q180 + q258) _ q267
   have q269 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q266 q268
   let q272 := OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + q139
   have q273 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q272 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ q258 q180 q79 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q221 q251 q156 q79
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 2 q79)))
   have q274 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q272 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q180 q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q156 q228 q221 q13
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q13)))
   have q276 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q265 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q229 q180 q79 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q221 _ q228 q79
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q79)))
   have q283 := fun (q218 : q6 = q6) (q219 : q11 = q11) (q220 : q221 = q128) (q222 : q13 = q11) (q223 : q6 < q122) (q224 : q79 < q13) => have q236 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q232 q235
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q218) :); have q244 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q219 :); have q245 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q238 q243 q244 :);
     have q253 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q249 q252 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q220) :); have q254 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q245 q253 :);
     have q255 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q236 q254 :); have q261 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q222 :); have q262 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q256 q260 q261 :);
     have q270 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q246 _ q6 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q139 _ _ q6
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q128 q6 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q6)))) q269 q223 :); have q271 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q262 q270 :);
     have q275 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q273 q274 q224 :); have q281 := (fun (q225 : OAI.NumberTheory.HeckeWeil.Money.scale 2 1 ≤ q79) => have q277 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q265 q272 _ _ q267)) q276 q225 :); have q278 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q275 q277 :);
     have q279 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q271 q278 :); have q280 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q255 q279 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q280 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q281 :)
   have q284 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 1 0 q5
   have q288 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 500 1 (Real.log 1)
   have q289 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 500 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q288
   have q290 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q85 _ q289
   have q291 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q110 _ q290
   have q292 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q78 _ q90
   have q293 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q86 _ q292
   have q294 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q82
   let q296 : ℝ := Nat.cast (ParamV.D A.u)
   have q300 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q296
   have q301 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q82) _ q300
   have q302 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ q301
   have q303 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q296) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q82)
   have q304 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ q303
   have q310 := fun (q295 : q296 = q82) (q297 : 1 ≤ q296) => have q299 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q295 :); have q305 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q302 q304 q299 :); have q308 := (fun
     (q298 : q82 < 1) => have q306 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ q296 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q296 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q296 q300)) q297) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q82 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q82 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q82 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q82))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _)) q298) :); have q307 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q305 q306 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q307 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q308 :)
   have q311 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q296
   have q312 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q2 Param.B
   have q313 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q2 (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q312 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q82
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199999999))
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q2 199999999))
   have q314 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q311 q313
   have q315 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q314 (ParamV.D_real A.u)
   have q316 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ q311
   have q324 := fun (q317 : 0 < q5) (q318 : 0 ≤ q2) => have q322 := (fun (q319 : q2 ≤ 0) => have q320 := (OAI.NumberTheory.HeckeWeil.Money.DB.powZero _ 399999 q318 q319 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q320 q317 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q322 :)
   have q325 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r A.u.base)) 50
   have q326 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X A.u) 100
   have q327 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r A.u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q326 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99))
   have q328 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q327 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
   have q329 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q328 (@And.left _ _ (@ParamV.P_bounds _))
   have q330 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q325 q329
   have q341 := fun (q73 : ¬q4 ≤ 2 * q3) => have q203 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le q4 _ q13 q79 q64 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q3 q5
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q56)) q73 :); have q204 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q203 :); have q205 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q202 q204 :);
     have q206 := (OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ q13 q64) q205 :); have q207 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q170
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q6) q30 q201 (OAI.NumberTheory.HeckeWeil.Money.DB.floorB q6) q206 :); have q208 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q117 q207 :);
     have q209 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q208 :); have q210 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q112 q116 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q209) :);
     have q285 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q283 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q6) q30 q284 q201 (OAI.NumberTheory.HeckeWeil.Money.DB.floorB q6) q204 :);
     have q286 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q216 _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ q217 q208 q285 :); have q287 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q116 q215 q286 :);
     have q331 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q324 q207 q330 :); have q332 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 200000000 q331 :); have q333 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q332
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q315) :); have q334 := (OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q316 q333 :); have q335 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q310 q315 q334 :);
     have q336 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ q294 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q335 :);
     have q337 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q291 q293 q336 :); have q338 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q287 q337 :); have q339 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q210 q338 :);
     have q340 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q106 q339 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q340 :)
   exact And.intro (Classical.byContradiction q72) (Classical.byContradiction q341))

set_option maxHeartbeats 4000000 in
lemma T_bounds (l : ℕ) : A.u.L ^ 100 ≤ A.T l := by
  by_cases h : 2^l = A.u.D
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 : ℝ := Nat.cast (T A l)
     let q3 := A.u.base
     let q4 : ℝ := Nat.cast (Param.r q3)
     let q5 := Real.log q4
     have q6 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q7 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q6 2
     have q13 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
     have q14 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q13
     have q20 := fun (q8 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q9 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q11 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q8 :);
       have q12 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q9 :); have q18 := (fun (q10 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
       have q15 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q14 q10 :); have q16 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q12 q15 :); have q17 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q11 q16 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q17 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q18 :)
     have q21 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q20 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q22 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q7 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q21
     have q23 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
     have q24 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
     have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q26 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
     have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q26 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q24 q27
     have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q28 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
     have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q23 q29
     have q31 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q30
     let q32 : ℝ := Nat.cast q3.t
     have q33 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q32
     have q34 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q31 q33
     have q35 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q34 (Param.t_big q3)
     have q36 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q35
     have q37 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q22 q36
     let q39 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q32)
     let q40 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q32
     have q43 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q39) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q40)
     have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q5) _ q43
     have q45 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q40) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q39)
     have q46 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q5) _ q45
     have q52 := fun (q38 : q39 = q40) (q41 : q39 ≤ q5) => have q47 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q44 q46 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q38) :); have q50 := (fun (q42 : q5 < q40) =>
       have q48 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q39 q5 q46 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)) q41)
       (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q5 q40 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)) q44 q42) :);
       have q49 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q47 q48 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q49 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q50 :)
     have q53 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q32 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q54 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
     have q55 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q53 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q54)
     have q56 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q32 q54
     have q57 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q3.t
     have q58 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q57 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q32 q32 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q33))
     have q59 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q58
     have q60 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q59 (Param.r_eq q3)
     have q61 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q56 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q60)
     have q62 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q52 q55 q61
     have q63 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5) q37 q62
     let q65 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q5
     have q67 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q5
     have q72 := fun (q64 : q65 ≤ 0) => have q70 := (fun (q66 : 0 < q5) => have q68 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q67 q66 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q68 q64 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q70 :)
     let q74 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q65
     let q75 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q5
     let q77 := ParamV.P A.u
     let q78 := q77 ^ 400000
     let q79 := Real.log q78
     let q80 := q65 ^ 100
     let q81 := Real.log q80
     let q86 := Real.log (q4 ^ 100)
     let q87 := Real.log q77
     let q91 := Real.log q32
     let q103 := Real.log q65
     have q106 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1774592 q81
     let q107 := OAI.NumberTheory.HeckeWeil.Money.scale 1774592 q79
     have q108 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q107 _ q106
     let q109 := Real.log q40
     let q110 := OAI.NumberTheory.HeckeWeil.Money.scale 24154494643158481190175874854062256556165037902540800 q109
     let q111 := OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663969524580953450 (Real.log (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q110
     have q112 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q111 _ q108
     let q113 := OAI.NumberTheory.HeckeWeil.Money.scale 24154494643158481190175874854062256556165037902540800 q91
     let q114 := q113 + OAI.NumberTheory.HeckeWeil.Money.scale 709836800000 q86
     let q115 := q114 + (OAI.NumberTheory.HeckeWeil.Money.scale 24154494643158481190175874854062256556165037902540800 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     have q116 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q115 _ q112
     let q117 := OAI.NumberTheory.HeckeWeil.Money.scale 241544946431584811901758748540622565561650379025408000000000000000000000000000000000000000000000000024154494643158481190175874854062256556165038080000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000 q5
     let q118 := OAI.NumberTheory.HeckeWeil.Money.scale 709836800000 q87 + OAI.NumberTheory.HeckeWeil.Money.scale 24154494643158481190175874854062256556165037902540800
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     let q119 := q117 + q118
     let q120 := Real.log q5
     let q121 := OAI.NumberTheory.HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000 q120
     let q122 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200 q103 + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     let q123 := q121 + q122
     let q124 := q119 + (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997440000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400000000000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663969524580953450
       (Real.log 1) + q123)
     have q125 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ q116
     have q126 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997440000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400000000000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663969524580953450
       (Real.log 1)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200 q122 _ q121 q103 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200 _ _ _ q103 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200 177459200 q103)))
     have q127 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ q126
     let q128 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q81
     let q129 := q128 + q107 + q111 + q115
     have q130 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q129 _ q127
     let q131 := OAI.NumberTheory.HeckeWeil.Money.scale 354918400 q103
     let q132 := q121 + (q131 + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)))
     let q133 := OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997440000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400000000000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663969524580953450
       (Real.log 1) + q132
     let q134 := q119 + q133 + q129
     have q135 := OAI.NumberTheory.HeckeWeil.Money.payScale 1774592 100 (q124 + q129) q134 q103 q130
     have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q133 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 709836800000 _ q118 q117 q87 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 709836800000 _ _ _ q87
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 709836800000 q87)))
     have q138 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q129 _ q137
     let q139 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q87 + OAI.NumberTheory.HeckeWeil.Money.scale 24154494643158481190175874854062256556165037902540800
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     let q140 := q117 + q139 + q133
     have q141 := OAI.NumberTheory.HeckeWeil.Money.payScale 1774592 400000 (q140 + q129) q134 q87 q138
     have q142 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q115 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1774592 _ _ q111 q79 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1774592 q107 _ q128 q79
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1774592 1774592 q79)))
     have q143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q140 _ q142
     have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q133 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 70983680000000 _ q117 q139 q5 (@OAI.NumberTheory.HeckeWeil.Money.payRight 70983680000000 _ _ _ q5
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 70983680000000 q5)))
     let q147 := q128 + OAI.NumberTheory.HeckeWeil.Money.scale 3549184 q79
     let q148 := q147 + q111
     let q149 := q148 + q115
     have q150 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q149 _ q146
     let q151 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q5
     let q152 := OAI.NumberTheory.HeckeWeil.Money.scale 241544946431584811901758748540622565561650379025408000000000000000000000000000000000000000000000000024154494643158481190175874854062256556165038080000000 1 + q151
     let q153 := q152 + q139 + q133
     have q154 := OAI.NumberTheory.HeckeWeil.Money.payScale 709836800000 100 (q153 + q149) (q140 + q149) q5 q150
     have q155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 24154494643158481190175874854062256556165037902540800 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 709836800000 _ _ q113 q86 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 709836800000 709836800000 q86))
     have q156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q148 _ q155
     have q157 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q153 _ q156
     have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q133 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 241544946431584811901758748540622565561650379025408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q152 q139 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 241544946431584811901758748540622565561650379025408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q151 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 24154494643158481190175874854062256556165038080000000 241544946431584811901758748540622565561650379025408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
     let q160 := OAI.NumberTheory.HeckeWeil.Money.scale 1419673600000 q86
     let q161 := q113 + q160
     let q162 := q148 + (q161 + (OAI.NumberTheory.HeckeWeil.Money.scale 24154494643158481190175874854062256556165037902540800 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q162 _ q159
     let q164 := OAI.NumberTheory.HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080000000 1 + q151
     let q165 := q164 + q139
     let q166 := q165 + q133
     let q167 := q166 + q162
     have q168 := OAI.NumberTheory.HeckeWeil.Money.payScale 24154494643158481190175874854062256556165037902540800 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q167
       (q153 + q162) 1 q163
     have q169 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q133 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 24154494643158481190175874854062256556165037902540800 q139 _ q164 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 24154494643158481190175874854062256556165037902540800 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 24154494643158481190175874854062256556165037902540800 24154494643158481190175874854062256556165037902540800 _)))
     have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q162 _ q169
     have q171 := OAI.NumberTheory.HeckeWeil.Money.payScale 24154494643158481190175874854062256556165037902540800 1 q167
       (q164 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q87 + OAI.NumberTheory.HeckeWeil.Money.scale 48308989286316962380351749708124513112330075805081600
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q133 + q162)
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q170
     have q175 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 24154494643158481190175874854062256556165037902540800 24154494643158481190175874854062256556165037902540800 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q175
     have q177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q161 _ q176
     have q178 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q148 _ q177
     have q179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q166 _ q178
     have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663969524580953450 24154494643158481190175874854062256556165037725081600
       (Real.log 1)
     have q182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997440000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400000000000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q181
     have q183 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q182
     have q184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q165 _ q183
     let q185 := q148 + (q161 + (OAI.NumberTheory.HeckeWeil.Money.scale 48308989286316962380351749708124513112330075805081600 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q186 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q185 _ q184
     have q189 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q190 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q189
     have q191 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q121 _ q190
     have q192 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997440000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400000000000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996967224094691576987506313453335106482220134562306035050
       (Real.log 1)) _ q191
     have q193 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q165 _ q192
     have q194 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q185 _ q193
     have q195 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q196 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q195
     have q197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48308989286316962380351749708124513112330075805081600 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q196
     have q198 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q161 _ q197
     have q199 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q148 _ q198
     let q200 := q121 + (q131 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)))
     let q201 := q165 + (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997440000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400000000000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996967224094691576987506313453335106482220134562306035050
       (Real.log 1) + q200)
     have q202 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q201 _ q199
     let q203 := q148 + (q161 + (OAI.NumberTheory.HeckeWeil.Money.scale 48308989286316962380351749708124513112330075805081600 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
     let q204 := q201 + q203
     have q205 := OAI.NumberTheory.HeckeWeil.Money.payScale 177459200 1 (q201 + q185) q204 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q202
     have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
     have q207 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q206
     have q208 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48308989286316962380351749708124513112330075805081600 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q207
     have q209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q161 _ q208
     have q210 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q148 _ q209
     have q211 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q201 _ q210
     have q212 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q205 q211
     have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 348449143727040986586495598010130648530943997440000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400000000000 354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q215 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996967224094691576987506313453335106482220134562306035050 (Real.log 1)) _ q214
     have q216 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q200 _ q215
     have q217 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q165 _ q216
     have q218 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q203 _ q217
     have q219 := OAI.NumberTheory.HeckeWeil.Money.payScale 177459200 2 q204
       (q165 + (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997440000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996967224094691576987506313453335106482220134562306035050
       (Real.log 1) + q200) + q203) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q218
     have q220 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996967224094691576987506313453335106482220134562306035050 177459200 (Real.log 1)
     have q221 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997440000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q220
     have q222 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q200 _ q221
     have q223 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q165 _ q222
     have q224 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q203 _ q223
     have q225 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q219 q224
     have q227 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200 177459200 q103
     have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q227
     have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q121 _ q228
     have q230 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997440000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996967224094691576987506313453335106482220134562483494250
       (Real.log 1)) _ q229
     have q231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q165 _ q230
     have q232 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q203 _ q231
     have q233 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997440000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996967224094691576987506313453335106482220134562483494250
       (Real.log 1)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200 _ q122 q121 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200 _ _ _ _ q189))
     have q234 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q165 _ q233
     have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q203 _ q234
     have q236 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997440000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996967224094691576987506313453335106482220134562483494250
       (Real.log 1)) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200 q121 _ q122 q120 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 24154494643158481190175874854062256556165038080000000 177459200 q120))
     have q237 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q165 _ q236
     have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q203 _ q237
     have q239 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q235 q238
     let q245 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q91 + q160 + (OAI.NumberTheory.HeckeWeil.Money.scale 48308989286316962380351749708124513112330075805081600 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q245 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 24154494643158481190175874854062256556165037902540800 _ q111 q147 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 24154494643158481190175874854062256556165037902540800 _ _ q110 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996918915105405260025125961703626981969107804486678412650 24154494643158481190175874854062256556165037902540800 _)))
     let q247 := OAI.NumberTheory.HeckeWeil.Money.scale 24154494643158481190175874854062256556165038257459200 q120 + q122
     let q248 := q165 + (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997440000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996967224094691576987506313453335106482220134562483494250
       (Real.log 1) + q247)
     have q249 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q248 _ q246
     have q250 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48308989286316962380351749708124513112330075805081600 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 24154494643158481190175874854062256556165037902540800 _ q113 q160 q91 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 24154494643158481190175874854062256556165037902540800 q91))
     have q251 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q148 _ q250
     have q252 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q248 _ q251
     have q253 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q249 q252
     have q254 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 24154494643158481190175874854062256556165037902540800 24154494643158481190175874854062256556165037902540800 q109
     have q255 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996918915105405260025125961703626981969107804486678412650 (Real.log (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q254
     have q256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q147 _ q255
     have q257 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q245 _ q256
     have q258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q248 _ q257
     have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 354918400 348449143727040986586495598010130648530943997440000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400000000000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q262 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996967224094691576987506313453335106482220134562483494250 (Real.log 1)) _ q261
     have q263 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q247 _ q262
     have q264 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q165 _ q263
     let q265 := OAI.NumberTheory.HeckeWeil.Money.scale 48308989286316962380351749708124513112330075805081600 q109
     let q266 := q147 + (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996918915105405260025125961703626981969107804486678412650 (Real.log (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q265)
     let q267 := q266 + q245
     have q268 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q267 _ q264
     let q269 := OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996967224094691576987506313453335106482220134562483494250
       (Real.log 1) + q247
     let q270 := q165 + q269 + q267
     have q271 := OAI.NumberTheory.HeckeWeil.Money.payScale 34844914372704098658649559801013064853094399744000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000 10000 q270 (q248 + q267)
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q268
     have q272 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q269 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 241544946431584811901758748540622565561650379025408000000000000000000000000000000000000000000000000024154494643158481190175874854062256556165038080000000 q164 _ q139 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 241544946431584811901758748540622565561650379025408000000000000000000000000000000000000000000000000024154494643158481190175874854062256556165038080000000 _ _ q151 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 24154494643158481190175874854062256556165038080000000 241544946431584811901758748540622565561650379025408000000000000000000000000000000000000000000000000024154494643158481190175874854062256556165038080000000 _)))
     have q273 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q267 _ q272
     let q274 := OAI.NumberTheory.HeckeWeil.Money.scale 241544946431584811901758748540622565561650379025408000000000000000000000000000000000000000000000000048308989286316962380351749708124513112330076160000000 1 + q151
     let q275 := q274 + q139 + q269
     have q276 := OAI.NumberTheory.HeckeWeil.Money.payScale 34844914372704098658649559801013064853094399744000000000000000000000000000000000000000000000000000003484491437270409865864955980101306485309440000000 6932 q270 (q275 + q267) 1 q273
     have q279 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q275 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 24154494643158481190175874854062256556165037902540800 _ q245 q266 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 24154494643158481190175874854062256556165037902540800 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 24154494643158481190175874854062256556165037902540800 _ _ _ _ q175)))
     have q280 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 24154494643158481190175874854062256556165037902540800 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 24154494643158481190175874854062256556165037902540800 _ q113 q160 q91 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 24154494643158481190175874854062256556165037902540800 q91))
     have q281 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q266 _ q280
     have q282 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q275 _ q281
     have q284 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 24154494643158481190175874854062256556165037902540800 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 709836800000 _ q160 q113 q86 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 709836800000 709836800000 q86))
     have q285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q266 _ q284
     have q286 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q275 _ q285
     have q287 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 709836800000 q87
     have q288 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 24154494643158481190175874854062256556165037902540800
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q287
     have q289 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q274 _ q288
     have q290 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q269 _ q289
     let q291 := q114 + (OAI.NumberTheory.HeckeWeil.Money.scale 24154494643158481190175874854062256556165037902540800 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     have q292 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q266 + q291) _ q290
     have q294 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996918915105405260025125961703626981969107804486678412650 (Real.log (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q265 _ q294
     have q296 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q147 _ q295
     have q297 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q291 _ q296
     let q298 := q274 + q118
     have q299 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q298 + q269) _ q297
     have q300 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996967224094691576987506313453335106482220134562483494250 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996918915105405260025125961703626981969107804486678412650
       (Real.log 1)
     have q301 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q300
     have q302 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q247 _ q301
     have q303 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q298 _ q302
     have q304 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q147 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q265) + q291) _ q303
     have q312 := fun (q305 : 0 < q40) (q306 : 0 ≤ q32) => have q310 := (fun (q307 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q308 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q307 q306 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q308 q305 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q310 :)
     have q319 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q254
     have q320 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q147 _ q319
     have q321 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q291 _ q320
     have q322 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q298 + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 696898287454081973172991196020261297061887994879999999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939049161906900
       (Real.log 1) + q247)) _ q321
     have q323 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 696898287454081973172991196020261297061887994879999999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939049161906900
       (Real.log 1)) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 24154494643158481190175874854062256556165037902540800 _ _ q122 q120
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 24154494643158481190175874854062256556165038257459200 24154494643158481190175874854062256556165037902540800 q120))
     have q324 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q298 _ q323
     let q325 := q147 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q110) + q291
     have q326 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q325 _ q324
     have q328 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3091775314324285592342511981319968839189124874594918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 696898287454081973172991196020261297061887994879999999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939049161906900
       (Real.log 1)) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 24154494643158481190175874854062256556165038080000000 q121 _ q122 q120
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 24154494643158481190175874854062256556165038080000000 24154494643158481190175874854062256556165038080000000 q120))
     let q329 := q152 + q118
     have q330 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q329 _ q328
     have q331 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q325 _ q330
     have q332 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650379025408000000000000000000000000000000000000000000000000024154494643158481190175874854062256556165038080000000 24154494643158481190175874854062256556165038080000000 1
     have q333 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q151 _ q332
     have q334 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q118 _ q333
     let q335 := OAI.NumberTheory.HeckeWeil.Money.scale 48308989286316962380351749708124513112330076160000000 q120 + q122
     let q336 := OAI.NumberTheory.HeckeWeil.Money.scale 3091775314324285592342511981319968839189124874594918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 696898287454081973172991196020261297061887994879999999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939049161906900
       (Real.log 1) + q335
     have q337 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q336 _ q334
     have q338 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q325 _ q337
     have q339 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q331 q338
     have q340 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 354918400 3091775314324285592342511981319968839189124874240000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q341 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 696898287454081973172991196020261297061887994879999999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939049161906900 (Real.log 1)) _ q340
     have q342 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q335 _ q341
     have q343 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q298 _ q342
     have q344 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q325 _ q343
     let q345 := q298 + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 696898287454081973172991196020261297061887994879999999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939049161906900
       (Real.log 1) + q335) + q325
     have q346 := OAI.NumberTheory.HeckeWeil.Money.payScale 24154494643158481190175874854062256556165038080000000 128 q345 (q298 + q336 + q325) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q344
     have q347 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q346
     have q348 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q339 q347
     let q349 := OAI.NumberTheory.HeckeWeil.Money.scale 3091775314324285592342511981319968839189124874594918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 696898287454081973172991196020261297061887994879999999999999999999999999999999999999999999999999993886139200096837012632275156962088451327939049161906900
       (Real.log 1) + q123
     have q350 := OAI.NumberTheory.HeckeWeil.Money.payScale 70983680000000 340282366920938463463374607431768211456 (q329 + q349 + q325) q345 (q120 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q348
     have q351 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 70983680000000 q5
     have q352 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 241544946431584811901758748540622565561650379025408000000000000000000000000000000000000000000000000024154494643158481190175874854062256556165038080000000 1) _ q351
     have q353 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q118 _ q352
     have q354 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q349 _ q353
     have q355 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q325 _ q354
     have q362 := fun (q356 : 0 < q65) => have q360 := (fun (q357 : q5 ≤ 0) => have q358 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q67 q357 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q358 q356 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q360 :)
     have q367 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663969524580953450 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663969524580953450
       (Real.log 1)
     have q368 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3091775314324285592342511981319968839189124874594918400 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q367
     have q369 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q123 _ q368
     have q370 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ q369
     have q371 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q325 _ q370
     have q372 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3091775314324285592342511981319968839189124874594918400 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663969524580953450
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q373 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663969524580953450 (Real.log 1)) _ q372
     have q374 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q123 _ q373
     have q375 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ q374
     have q376 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q325 _ q375
     let q377 := q119 + (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997440000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094399175871850 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663969524580953450
       (Real.log 1) + q123)
     have q378 := OAI.NumberTheory.HeckeWeil.Money.payScale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663969524580953450 1
       (q119 + (OAI.NumberTheory.HeckeWeil.Money.scale 3091775314324285592342511981319968839189124874594918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663969524580953450
       (Real.log 1) + q123) + q325) (q377 + q325) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q376
     have q379 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q291 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663969524580953450 _ q111 q147 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663969524580953450 _ _ q110 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663969524580953450 _)))
     have q380 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q377 _ q379
     have q381 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q378 q380
     have q383 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q291 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1774592 _ q147 q111 q79 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1774592 q107 _ q128 q79
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1774592 1774592 q79)))
     have q384 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q377 _ q383
     have q386 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 24154494643158481190175874854062256556165037902540800 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q196
     have q387 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q114 _ q386
     let q388 := OAI.NumberTheory.HeckeWeil.Money.scale 1774592 q81 + q107 + q111
     have q389 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q388 _ q387
     have q390 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q377 _ q389
     let q391 := q388 + q115
     let q392 := q377 + q391
     have q393 := OAI.NumberTheory.HeckeWeil.Money.payScale 43325 4096 q392 (q377 + (q388 + q291)) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q390
     have q394 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 348449143727040986586495598010130648530943997440000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094399175871850 824128150 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q395 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 348449143727040986586495598010130648530943997439999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663969524580953450 (Real.log 1)) _ q394
     have q396 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q123 _ q395
     have q397 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ q396
     have q398 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q391 _ q397
     have q399 := OAI.NumberTheory.HeckeWeil.Money.payScale 43325 19022 q392 (q124 + q391) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q398
     have q408 := fun (q73 : q74 = q75 → q39 = q40 → 0 < q65 → q5 ≤ q39 → 0 < q40) (q76 : q79 ≤ q81) (q82 : Real.log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q83 : q40 ≤ q5) (q84 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < 1) (q85 : q86 ≤ q87) (q88 : q5 ≤ q39) (q89 : q39 = q40) (q90 : Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q91) (q92 : OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 19022 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q93 : Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q94 : Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
       (q95 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q96 : Real.log 1 = 0) (q97 : 0 ≤ q32) (q98 : Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q99 : OAI.NumberTheory.HeckeWeil.Money.scale 1
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (q100 : q86 = q75) (q101 : q79 = OAI.NumberTheory.HeckeWeil.Money.scale 400000 q87) (q102 : q81 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q103) (q104 : q74 = q75) =>
       have q136 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q125 q135 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q81 _ q102) :); have q144 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q141 q143
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q101) :); have q145 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q136 q144 :); have q158 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q154 q157
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q100) :); have q172 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q168 q171 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q99) :);
       have q173 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q158 q172 :); have q174 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q145 q173 :); have q180 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q170 q179
       (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q98) :); have q187 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 24154494643158481190175874854062256556165037725081600 _) q186
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q96) :); have q188 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q180 q187 :); have q213 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q194 q212
       (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q94) :); have q226 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q211 q225 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q93) :);
       have q277 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q271 q276 q95 :); have q283 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q279 q282 q90 :);
       have q293 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q286 q292 q85 :); have q382 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q371 q381 q82 :);
       have q385 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q384 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1774592 _ _ q377 q81 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1774592 _ _ q291 q81 q112)) q76 :);
       have q400 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q393 q399 q92 :); have q401 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q385 q400 :); have q402 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q382 q401 :);
       have q406 := (fun (q105 : 0 < q65) => have q240 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q232 q239 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q103 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ q5 q105)) :);
       have q241 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q226 q240 :); have q242 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q213 q241 :); have q243 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q188 q242 :);
       have q244 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q174 q243 :); have q259 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ (q73 q104 q89 q105 q88) :);
       have q260 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q253 q258 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q259) :); have q278 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q260 q277 :);
       have q313 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q312 (q73 q104 q89 q105 q88) q97 :); have q314 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q6 _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) q313 q84 :); have q315 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q299 q304 q314 :); have q316 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q293 q315 :);
       have q317 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q283 q316 :); have q318 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q278 q317 :); have q327 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q322 q326
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q40 q109 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q40) _ q5 q120 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5) (q73 q104 q89 q105 q88) q83) :);
       have q363 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q362 q105 :); have q364 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5) 128 q363 :);
       have q365 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q350 q355 q364 :); have q366 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q327 q365 :); have q403 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q366 q402 :);
       have q404 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q318 q403 :); have q405 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q244 q404 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q405 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q406 :)
     let q414 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q65
     let q415 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q40
     let q416 := q415 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q39
     let q417 := q75 + q414 + q416
     have q418 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q417 (q75 + q74 + q416) q65 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q65 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q74 q75 q65
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q65)))
     let q419 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q5 + q414
     have q420 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q417 (q419 + q416) q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q416 q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q75 _ q414 q5
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q5)))
     have q424 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q39
     have q425 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q415 _ q424
     have q426 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q419 _ q425
     have q427 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q40
     let q428 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q39
     have q429 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q428 _ q427
     have q430 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q419 _ q429
     let q433 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q40 + q428
     have q434 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q419 + q433)
     have q435 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q5) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q65)
     have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q433 _ q435
     have q444 := fun (q409 : q74 = q75) (q410 : q39 = q40) (q411 : 0 < q65) (q412 : q5 ≤ q39) => have q421 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q409 :);
       have q422 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q418 q420 q421 :); have q423 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q410 :);
       have q431 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q426 q430 q423 :); have q432 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q422 q431 :);
       have q437 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q434 q436 q411 :); have q438 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q5
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q75 _ q74 q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q5))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q416 _ q39 q425) q412 :); have q442 := (fun (q413 : q40 ≤ 0) =>
       have q439 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 100 _ _ _ q40 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q433 _ q40 q429)
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) q413) q438 :); have q440 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q437 q439 :); have q441 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q432 q440 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q441 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q442 :)
     have q445 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q444
     have q446 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q78
     have q447 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q80
     have q448 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ q4 q56 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q60))
     have q449 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X A.u) 100
     have q450 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q449 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q4 99))
     have q451 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q77
     have q452 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q450 q451
     have q453 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q452 (@And.left _ _ (@ParamV.P_bounds _))
     have q454 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q448 q453
     have q455 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 400000 q454
     have q459 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q78) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2)
     have q460 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q80) _ q459
     have q461 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q78) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q80)
     have q469 := fun (q456 : q2 < q80) (q457 : q78 ≤ q2) => have q462 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q460 q461 q456 :); have q464 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q78 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q78 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q78))) q460 q457 :); have q467 := (fun (q458 : q80 < q78) =>
       have q463 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q461 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q78 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q78
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q78))) q458 :); have q465 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q463 q464 :); have q466 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q462 q465 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q466 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q467 :)
     have q470 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.L A.u) 100
     have q471 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
     have q472 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q65 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q5 _)) q471
     have q473 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q65 99
     have q474 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q472 q473
     have q475 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q5 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q470 q474
     have q476 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q475 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
     have q479 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q77 (200 * Param.A)
     have q480 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul 200 Param.A
     have q481 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199
     have q482 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1999
     have q483 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q481 q482
     have q484 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 199 0 1999 0 399999 0 rfl
     have q485 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q483 q484
     have q486 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (Nat.cast 200 * Nat.cast 2000) _ q480 q485
     have q487 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q451 q486
     have q488 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q77 399999
     have q489 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q487 q488
     have q490 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q479 q489
     have q491 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q490 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
     have q492 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q491 (@And.left _ _ (@T_full X A l h))
     have q495 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q6 1
     have q501 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
     have q502 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q501
     have q508 := fun (q496 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q497 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q499 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) q496 :);
       have q500 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) q497 :); have q506 := (fun (q498 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
       have q503 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) q502 q498 :); have q504 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q500 q503 :); have q505 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q499 q504 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q505 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q506 :)
     have q509 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q508 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q510 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q495 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q509
     have q520 := fun (q511 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q512 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q514 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) q511 :);
       have q515 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) q512 :); have q518 := (fun (q513 : 1 ≤ Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q516 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q515
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) q513) :); have q517 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q514 q516 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q517 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q518 :)
     have q521 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q520 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q522 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q448 q453
     have q523 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
     have q524 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl
     have q525 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl
     have q526 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q33
     have q527 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have q528 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q4 100
     have q529 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q77 400000
     have q530 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q65 100
     have q531 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q5
     have q535 := fun (q1 : (¬ParamV.L A.u ^ 100 ≤ q2 :)) => have q477 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q476 q1 :); have q478 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q477 :);
       have q493 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q469 q478 q492 :); have q494 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q446 _ _ _ q447 q455 q493 :);
       have q532 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q408 q445 q494 q510 q62 q521 q522 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe q4 _ (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ q4 q56
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q60)) (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q4 _ q60)) q55 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q32
       (@Real.exp_pos _) q35) q523 q524 q525 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper Real.log_one q526 (@Real.log_exp _) q527 q528 q529 q530 q531 :); have q533 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q72 q532 :);
       (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q63 q533 :)
     exact Classical.byContradiction q535)
  · exact (A.T_coarse h).1

lemma T_pos (l : ℕ) : 0 < A.T l := by (set_option backward.isDefEq.respectTransparency false in
                                       let q3 := A.u.base
                                       let q4 := Real.log (Nat.cast (Param.r q3))
                                       let q5 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q4
                                       let q6 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q5
                                       let q7 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q4
                                       let q9 : ℝ := Nat.cast q3.t
                                       let q10 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q9)
                                       let q11 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q9
                                       let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q10
                                       let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q11 + q15
                                       let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q4 + q6 + q16
                                       let q18 := q7 + q6 + q16
                                       have q19 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q17 q18 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q7 q6 q4
                                         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q4)))
                                       let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q5
                                       have q21 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q17 (q20 + q16) q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q16 q5 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q6 _ _ q5
                                         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)))
                                       have q23 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q11
                                       have q24 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q23
                                       have q25 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ q24
                                       have q26 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q10
                                       have q27 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q11) _ q26
                                       have q28 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ q27
                                       have q32 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q7 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)
                                       have q33 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q32
                                       have q40 := fun (q2 : q6 = q7) (q8 : q10 = q11) (q12 : q10 ≤ q4) (q13 : 0 < q11) => have q22 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q19 q21
                                         (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q2) :); have q29 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q25 q28 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q8) :);
                                         have q30 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q22 q29 :); have q31 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q20 _ _ q4
                                         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q7 _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q4))) q12 :); have q38 := (fun (q14 : q5 ≤ 0) =>
                                         have q34 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q33 (OAI.NumberTheory.HeckeWeil.Money.payZero 1 q18) q14 :); have q35 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _
                                         (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q16 _ q11 q24) q13) q34 :);
                                         have q36 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q31 q35 :); have q37 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q30 q36 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q37 :) :);
                                         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q38 :)
                                       have q41 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q4
                                       have q42 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q9 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                       have q43 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                       have q44 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q42 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q43)
                                       have q45 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q9 q43
                                       have q46 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r q3))
                                       have q47 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q3.t
                                       have q48 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q47 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q9 q9 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q9)))
                                       have q49 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q46 q48
                                       have q50 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q49 (Param.r_eq q3)
                                       have q51 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q45 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q50)
                                       have q61 := fun (q52 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                         (q53 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                         have q55 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                                         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q52 :); have q56 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
                                         (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
                                         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q53 :); have q59 := (fun (q54 : Real.log
                                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q57 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q56 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                         (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q54) :);
                                         have q58 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q55 q57 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q58 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q59 :)
                                       have q62 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q61 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                       have q63 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                       have q64 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                       have q65 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                       have q66 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                       have q67 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q66 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                       have q68 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q64 q67
                                       have q69 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q68 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                       have q70 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q63 q69
                                       have q71 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q70
                                       have q72 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q71 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q9)
                                       have q73 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q72 (Param.t_big q3)
                                       have q74 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q73
                                       have q75 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q62 q74
                                       have q76 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q40 q41 q44 q51 q75
                                       have q77 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q76
                                       have q78 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.L A.u) 100
                                       have q79 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
                                       have q80 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _
                                         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q4 _)) q79
                                       have q81 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q5 99
                                       have q82 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q80 q81
                                       have q83 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q4 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q78 q82
                                       have q84 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (T A l))
                                       have q85 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q83 q84
                                       have q86 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q85 (@T_bounds X A l)
                                       have q87 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q77 q86
                                       have q88 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_lt _ _ _ _ OAI.NumberTheory.HeckeWeil.Money.Translate.nzero q84
                                       have q92 := fun (q1 : ¬0 < T A l) => have q89 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q88 q1 :); have q90 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q89 :);
                                         (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q87 q90 :)
                                       exact Classical.byContradiction q92)

lemma rate_coarse {l : ℕ} (hl : 2^l ≠ A.u.D) : A.rate l = 20 * A.u.dim := if_neg hl

lemma rate_full {l : ℕ} (hl : 2^l = A.u.D) :
    A.rate l = 1 / A.u.P ^ (2000 * Param.A) := if_pos hl

set_option maxHeartbeats 4000000 in
lemma rate_bounds (l : ℕ) : 0 < A.rate l ∧ A.rate l ≤ 20 * A.u.dim := by
  unfold rate
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := 2 ^ l
   let q3 := ParamV.D A.u
   let q4 := ParamV.P A.u
   let q5 := 1 / q4 ^ (2000 * Param.A)
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
   let q7 : ℝ := Nat.cast A.u.dim
   let q8 := 20 * q7
   have q13 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have q14 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ 1 _ q13 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7)
   have q15 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q14 (And.left (ParamV.dim_bounds A.u))
   have q16 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q15
   have q22 := fun (q17 : OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0 * q7 ≤ 0) => have q20 := (fun (q18 : 0 < q7) => OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q7 _
     (@OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 19 0 q7) q18) q17 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q20 :)
   have q27 := fun (q12 : ¬0 < q8) => have q23 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_lt _ q8 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q7 q7 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 19) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7))) q12 :);
     have q24 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q23 :); have q25 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q22 q24 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q16 q25 :)
   have q31 := fun (q28 : ¬q8 ≤ q8) => have q29 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le q8 q8 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q7 q7
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 19) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q7 q7 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 19)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7))) q28 :); have q30 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q29 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q30 :)
   have q32 := And.intro (Classical.byContradiction q27) (Classical.byContradiction q31)
   have q33 := fun (q1 : ¬q2 = q3) => have q9 := (@congrArg _ Prop _ _ (LT.lt 0) (@if_neg _ (instDecidableEqNat q2 q3) q1 ℝ q5 q8) :); have q10 := (congrFun' (@congrArg ℝ _ _ q8 LE.le (@if_neg _
     (instDecidableEqNat q2 q3) q1 ℝ q5 q8)) q8 :); have q11 := (id (congr (@congrArg _ (Prop → Prop) _ _ And q9) q10) :); (Eq.mpr q11 q32 :)
   have q39 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   let q40 := A.u.base
   let q41 : ℝ := Nat.cast q40.t
   have q42 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q41 q39
   let q43 : ℝ := Nat.cast (Param.r q40)
   have q44 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q43
   have q45 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q40.t
   have q46 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q45 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q41 q41 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q41)))
   have q47 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q44 q46
   have q48 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q47 (Param.r_eq q40)
   have q49 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q42 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q48)
   have q50 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q49
   have q51 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X A.u) 100
   have q52 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q43 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q51 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q43 q43 _ _ q44 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q43 99))
   have q53 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q52 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4)
   have q54 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q53 (@And.left _ _ (@ParamV.P_bounds _))
   have q55 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q50 q54
   let q57 := q4 ^ 4000000
   have q63 := fun (q56 : q57 ≤ 0) => have q61 := (fun (q58 : 0 < q4) => have q59 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 4000000 q58 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q59 q56 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q61 :)
   let q65 := q57⁻¹
   have q71 := fun (q64 : q65 ≤ 0) => have q69 := (fun (q66 : 0 < q57) => have q67 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q57) q66 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q67 q64 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q69 :)
   have q72 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q4 (2000 * Param.A)
   have q73 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul 2000 Param.A
   have q74 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (Nat.cast 2000 * Nat.cast 2000) _ q73 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1999) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1999)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 1999 0 1999 0 3999999 0 rfl))
   have q75 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q74
   have q76 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q4 3999999
   have q77 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q75 q76
   have q78 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q72 q77
   have q79 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q78
   have q80 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q79
   have q81 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' q65
   have q82 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q80 q81
   have q83 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv _ _) q82
   have q84 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_lt _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q83
   have q90 := fun (q38 : ¬0 < q5) => have q85 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q84 q38 :); have q86 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q85 :);
     have q87 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q71 q86 :); have q88 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q63 q87 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q55 q88 :)
   let q92 := Real.log q4
   have q93 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 81920000000000 q92
   let q94 := Real.log q43
   let q95 := OAI.NumberTheory.HeckeWeil.Money.scale 8192000000000000 q94
   have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q95 _ q93
   have q97 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 425252419892 1) _ q96
   let q98 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q41
   let q99 := OAI.NumberTheory.HeckeWeil.Money.scale 8192000000000000 q98
   let q100 := OAI.NumberTheory.HeckeWeil.Money.scale 613551320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q99
   let q101 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0 * q7)
   let q102 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q101
   let q103 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log 1) + q102
   let q104 := q100 + q103
   have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q97
   let q106 := Real.log q7
   let q107 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q106
   let q108 := Real.log q57
   let q109 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q108
   let q110 := Real.log q65
   let q111 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q110
   let q112 := q107 + (q109 + q111)
   let q113 := Real.log (q43 ^ 100)
   let q114 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q41)
   let q115 := OAI.NumberTheory.HeckeWeil.Money.scale 8192000000000000 q114
   let q116 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000000000 q113 + q115 + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)))
   let q117 := q112 + q116
   have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _ q105
   let q119 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q92
   let q120 := OAI.NumberTheory.HeckeWeil.Money.scale 425252419892 1 + (q119 + q95)
   let q121 := q120 + q104
   let q122 := OAI.NumberTheory.HeckeWeil.Money.scale 425252419892 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000000000 q92 + q95)
   have q123 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 4000000 (q121 + q117) (q122 + q104 + q117) q92 q118
   have q124 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q108
   have q125 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q111 _ q124
   have q126 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ q125
   have q127 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q126
   have q128 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q121 _ q127
   have q129 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q4 4000000
   have q130 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q123 q128 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q129)
   have q131 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q110
   have q132 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q108) _ q131
   have q133 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ q132
   have q134 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q133
   have q135 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q121 _ q134
   let q136 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q110
   have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q136 _ q124
   have q138 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ q137
   have q139 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q138
   have q140 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q121 _ q139
   have q141 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q140
   have q142 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (Real.log_inv q57)
   have q143 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q135 q141 q142
   have q144 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q130 q143
   have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8192000000000000 q94
   have q146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ q145
   have q147 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 425252419892 1) _ q146
   have q148 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q147
   let q149 := q109 + q136
   let q150 := q107 + q149
   let q151 := q150 + q116
   have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q151 _ q148
   let q153 := q119 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q94
   let q154 := OAI.NumberTheory.HeckeWeil.Money.scale 425252419892 1 + q153
   let q155 := q154 + q104
   have q156 := OAI.NumberTheory.HeckeWeil.Money.payScale 81920000000000 100 (q155 + q151) (q121 + q151) q94 q152
   have q157 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000000000 81920000000000 q113
   let q158 := OAI.NumberTheory.HeckeWeil.Money.scale 163840000000000 q113
   have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000000000 (OAI.NumberTheory.HeckeWeil.Money.scale 81920000000000 q113) q158 q115 q113 q157
   have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))) _ q159
   have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q150 _ q160
   have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q155 _ q161
   have q163 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q156 q162 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q113 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q43 100))
   have q164 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q103 _ q100 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q102 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 _)))
   let q165 := q158 + q115
   let q166 := q165 + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)))
   let q167 := q150 + q166
   have q168 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q167 _ q164
   have q169 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ Real.log_one
   have q170 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 40960000 _) q168 q169
   have q171 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q163 q170
   have q172 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q144 q171
   have q173 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 613510360000 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q99 _ q173
   let q175 := OAI.NumberTheory.HeckeWeil.Money.scale 61440000 (Real.log 1) + q102
   have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q175 _ q174
   have q177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ q176
   have q178 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q167 _ q177
   let q179 := q154 + (OAI.NumberTheory.HeckeWeil.Money.scale 613510360000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q99 + q175)
   let q180 := q179 + q167
   have q181 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 2 q180 (q154 + (q100 + q175) + q167) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q178
   have q182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q175 _ q100 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ q102 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 61440000 20480000 _)))
   have q183 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q167 _ q182
   have q184 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q181 q183
   have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
   have q186 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))) _ q185
   have q187 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q165 _ q186
   have q188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q150 _ q187
   have q189 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q188
   have q190 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q184 q189 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
   have q191 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))
   have q192 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q191
   have q193 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q165 _ q192
   have q194 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q150 _ q193
   have q195 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q194
   let q196 := q165 + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)))
   have q197 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 1 (q179 + (q150 + q196)) q180 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)) q195
   have q198 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q197 q189
   have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q196 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 q107 _ q149 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 _)))
   have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q199
   have q201 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q198 q200 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 19 4 1 3 rfl))
   have q202 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q190 q201
   have q203 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8192000000000000 q98
   have q204 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 613510360000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q203
   have q205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q175 _ q204
   have q206 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ q205
   let q207 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q106 + q149
   have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q207 + q196) _ q206
   have q209 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192000000000000 q115 _ q158 q114 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8192000000000000 8192000000000000 q114))
   have q210 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q207 _ q209
   let q211 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q98
   let q212 := OAI.NumberTheory.HeckeWeil.Money.scale 613510360000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q211
   let q213 := q154 + (q212 + q175)
   have q214 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q213 _ q210
   have q215 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q41 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q216 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q215 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q39)
   have q217 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q208 q214 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q216)
   have q218 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0))
   have q219 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q106) _ q218
   have q220 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q149 _ q219
   let q221 := q158 + OAI.NumberTheory.HeckeWeil.Money.scale 16384000000000000 q114
   let q222 := q221 + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)))
   have q223 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q220
   have q224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q213 _ q223
   have q225 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000 q106
   have q226 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0))) _ q225
   have q227 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q149 _ q226
   have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q227
   have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q213 _ q228
   have q230 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q224 q229
   have q231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q175 _ q212 q101 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q102 _ _ q101
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q101)))
   let q232 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 19 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q106 + q149
   let q233 := q232 + q222
   have q234 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q233 _ q231
   have q235 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q7 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 19 0 q7) q16)
   have q236 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q230 q234 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q235)
   have q237 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q217 q236
   have q238 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q202 q237
   have q239 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q172 q238
   have q240 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 425252419892 1
   have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q153 _ q240
   let q242 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q101
   let q243 := OAI.NumberTheory.HeckeWeil.Money.scale 61440000 (Real.log 1) + q242
   let q244 := q212 + q243
   have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q244 _ q241
   have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q233 _ q245
   let q247 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q153
   let q248 := q247 + q244 + q233
   have q249 := OAI.NumberTheory.HeckeWeil.Money.payScale 61355132 6931 q248 (q154 + q244 + q233) 1 q246
   have q250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q247 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 613551320000 q212 _ q243 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 613551320000 _ _ q211 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 613510360000 613551320000 _)))
   have q251 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q233 _ q250
   let q252 := q247 + (OAI.NumberTheory.HeckeWeil.Money.scale 1227061680000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q211 + q243) + q233
   have q253 := OAI.NumberTheory.HeckeWeil.Money.payScale 61355132 10000 q248 q252 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q251
   have q254 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q249 q253 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
   have q255 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 613598870000 613462810000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q256 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q211 _ q255
   have q257 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q243 _ q256
   have q258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q247 _ q257
   have q259 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q233 _ q258
   let q260 := OAI.NumberTheory.HeckeWeil.Money.scale 613598870000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q211 + q243
   let q261 := q247 + q260 + q233
   have q262 := OAI.NumberTheory.HeckeWeil.Money.payScale 61346281 10000 q261 q252 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q259
   have q263 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q262 (@OAI.NumberTheory.HeckeWeil.Money.payScale 61346281 6932 q261 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 425252419892 _ _ q233 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 425252419892 q247 q154 q260 _ q241))) OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q264 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q254 q263
   have q265 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 613551320000 47550000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q211 _ q265
   have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q243 _ q266
   have q268 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ q267
   have q269 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q233 _ q268
   let q270 := OAI.NumberTheory.HeckeWeil.Money.scale 613551320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q211
   let q271 := q154 + (q270 + q243)
   let q272 := q271 + q233
   let q273 := q154 + q260 + q233
   have q274 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 9510 q272 q273 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q269
   let q275 := q221 + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)))
   let q276 := q232 + q275
   have q277 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 4096 q272 (q271 + q276) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q233 _ q271 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q222 _ q232 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ q221 _ q192)))
   have q278 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
   have q279 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q274 q277 q278
   have q280 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ q243 q270 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ _ q242 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 20480000 _)))
   have q281 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q280
   have q282 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q275 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000 _ q107 q149 q106 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 _ _ _ q106 q225))
   let q283 := q270 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log 1) + q242)
   let q284 := q154 + q283
   have q285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q284 _ q282
   have q286 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q15
   have q287 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q281 q285 q286
   have q288 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q279 q287
   have q289 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q264 q288
   have q290 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000 (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8192000000000000 q115 _ q158 q114 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8192000000000000 8192000000000000 q114))
   have q291 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q150 _ q290
   have q292 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q284 _ q291
   have q293 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q292 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8192000000000000 q284 _ q167 q94 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8192000000000000 q154 q120 q283 q94 q147))
     (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q43 q42 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q48))
   have q294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q103 _ q270 q101 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q102 q242 _ q101
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000 20480000 q101)))
   have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q167 _ q294
   have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q166 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q149 _ q107 q110 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000 q136 q111 q109 q110 q131))
   let q297 := q270 + q103
   let q298 := q120 + q297
   have q299 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q298 _ q296
   have q305 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 613551320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q203
   have q306 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q305
   have q307 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q122 _ q306
   have q308 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _ q307
   have q318 := fun (q309 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q310 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q312 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q309 :);
     have q313 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q310 :); have q316 := (fun (q311 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q314 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q313
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _))
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q311) :); have q315 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q312 q314 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q315 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q316 :)
   have q319 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q318 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q320 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
   have q321 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q322 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
   have q323 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q322 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q324 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q13 q323
   have q325 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q324 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
   have q326 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q320 q325
   have q327 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q326
   have q328 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q41
   have q329 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q327 q328
   have q330 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q329 (Param.t_big q40)
   have q331 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q330
   have q332 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q319 q331
   have q333 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 8192000000000000 _) q308 q332
   have q334 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 81920000000000 _ _ _ q113 q92 (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920000000000 q117 _ q298 q113
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920000000000 q116 q166 q112 q113 q160)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000000000 q298 _ q117 q92
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000000000 q120 q122 q297 q92 q97)) (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q4 q50 q54)) q333
   have q338 := fun (q91 : ¬q5 ≤ q8) => have q300 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le q5 q8 q65 _ q83 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q7 q7
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 19) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7))) q91 :); have q301 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q300 :);
     have q302 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q7 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 19 0 q7) q16) q301 :);
     have q303 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q295 q299 q302 :); have q304 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q293 q303 :); have q335 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q304 q334 :);
     have q336 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q289 q335 :); have q337 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q239 q336 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q337 :)
   have q339 := And.intro (Classical.byContradiction q90) (Classical.byContradiction q338)
   have q340 := fun (q34 : q2 = q3) => have q35 := (@congrArg _ Prop _ _ (LT.lt 0) (@if_pos _ (instDecidableEqNat q2 q3) q34 ℝ q5 q8) :); have q36 := (congrFun' (@congrArg ℝ _ _ q5 LE.le (@if_pos _
     (instDecidableEqNat q2 q3) q34 ℝ q5 q8)) q8 :); have q37 := (congr (@congrArg _ (Prop → Prop) _ _ And q35) q36 :); (Eq.mpr (id q37) q339 :)
   exact @Decidable.casesOn (q2 = q3) (fun (x : Decidable (q2 = q3)) => @And (@LT.lt ℝ _ 0 (@ite ℝ (q2 = q3) (instDecidableEqNat q2 q3) q5 q8)) (@LE.le ℝ _ (@ite ℝ (q2 = q3) (instDecidableEqNat q2 q3) q5 q8) q8))
     (instDecidableEqNat q2 q3) q33 q340)

lemma rate_pos (l : ℕ) : 0 < A.rate l := (A.rate_bounds l).1

lemma defect_coarse {l : ℕ} (hl : 2^l ≠ A.u.D) :
    A.defect l = 1 / A.u.L ^ 90 := if_neg hl

lemma defect_full {l : ℕ} (hl : 2^l = A.u.D) :
    A.defect l = 1 / A.u.P ^ (190 * Param.A) := if_pos hl

set_option maxHeartbeats 4000000 in
lemma defect_bounds (l : ℕ) :
    A.u.L / A.T l ≤ A.defect l ∧ A.defect l ≤ 1 / A.u.L ^ 90 := by
  by_cases h : 2^l = A.u.D
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := ParamV.L A.u
     let q3 : ℝ := Nat.cast (T A l)
     let q4 := defect A l
     let q5 := q3⁻¹
     let q6 := Real.log q5
     have q7 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q6
     let q8 := ParamV.P A.u
     let q9 := Real.log q8
     let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 39600000 q9
     have q11 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q7
     let q12 := A.u.base
     let q13 : ℝ := Nat.cast (Param.r q12)
     let q14 := Real.log q13
     let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 160000000 q14
     have q16 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q15 _ q11
     let q17 := Real.log q3
     let q18 := Real.log q14
     let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q18
     let q20 := q5 * q14
     let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log q20)
     let q22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q20
     let q23 := Real.log q22
     let q24 := q21 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q23
     have q25 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q17 + q19 + q24) _ q16
     let q26 := q8 ^ 380000
     let q27 := Real.log q26
     let q28 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q27
     let q29 := q26⁻¹
     let q30 := Real.log q29
     let q31 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q30
     let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + (q28 + q31)
     let q33 := q8 ^ 400000
     let q34 := Real.log q33
     let q35 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q14
     let q36 := Real.log q35
     let q37 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q36
     let q38 := q35 ^ 100
     let q39 := Real.log q38
     let q40 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q39
     let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 1600000 (Real.log (q13 ^ 100))
     let q42 := q40 + q41
     let q43 := OAI.NumberTheory.HeckeWeil.Money.scale 99 q34 + q37 + q42
     let q44 := q32 + q43
     have q45 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q25
     have q46 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q17
     have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q19 _ q46
     have q48 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ q47
     let q49 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q6
     let q50 := q15 + (q10 + q49)
     have q51 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q50 _ q48
     have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q51
     have q53 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q52
     have q54 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (Real.log_inv q3)
     have q55 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q45 q53 q54
     have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q28 q31 q27
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q27))
     have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q56
     let q58 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q17 + q19
     let q59 := q58 + q24
     let q60 := q50 + q59
     have q61 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q60 _ q57
     have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q59 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 38000000 _ _ q15 q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 38000000 q10 _ q49 q9
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 39600000 38000000 q9)))
     let q63 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q27 + q31) + q43
     have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q63 _ q62
     let q65 := q15 + (OAI.NumberTheory.HeckeWeil.Money.scale 77600000 q9 + q49) + q59
     have q66 := OAI.NumberTheory.HeckeWeil.Money.payScale 100 380000 (q60 + q63) (q65 + q63) q9 q64
     have q67 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q8 380000
     have q68 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q67
     have q69 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q61 q66 q68
     have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q30
     have q71 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ q70
     have q72 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q71
     have q73 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q72
     have q74 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q65 _ q73
     have q75 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (Real.log_inv q26)
     have q76 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payNeg 100 _ _ q27 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q63 q44 q65 q27 q57)) q74 q75
     have q77 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q69 q76
     have q78 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q55 q77
     have q79 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q59 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 39600000 _ _ q15 q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 39600000 _ _ q49 q9
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 38000000 39600000 q9)))
     let q80 := q28 + OAI.NumberTheory.HeckeWeil.Money.scale 200 q30
     let q81 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q80
     let q82 := q81 + q43
     have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q82 _ q79
     let q84 := OAI.NumberTheory.HeckeWeil.Money.scale 38000000 q9 + q49
     let q85 := q15 + q84 + q59
     have q86 := OAI.NumberTheory.HeckeWeil.Money.payScale 99 400000 (q85 + q82) (q65 + q82) q9 q83
     have q87 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q81 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 99 _ _ q42 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 99 _ _ q37 q34
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 99 99 q34)))
     have q88 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q85 _ q87
     have q89 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q8 400000
     have q90 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q86 q88 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q89)
     have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q36
     let q92 := OAI.NumberTheory.HeckeWeil.Money.scale 198 q34
     have q93 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q92 _ q91
     have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q42 _ q93
     have q95 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q81 _ q94
     have q96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q85 _ q95
     let q97 := q92 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q36
     let q98 := q92 + q37
     let q99 := q98 + q42
     let q100 := q81 + q99
     have q101 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q85 + (q81 + (q97 + q42))) (q85 + q100) q36 q96
     have q102 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q81 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q42 _ q97 q39 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q40 _ q41 q39
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q39)))
     have q103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q85 _ q102
     have q104 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q35 100
     have q105 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q101 q103 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q104)
     have q106 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q90 q105
     let q107 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q39
     let q108 := q81 + (q97 + (q107 + q41))
     have q109 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q108 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 160000000 _ _ q59 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 160000000 _ q15 q84 q14
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 160000000 q14)))
     let q110 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q14
     let q111 := q110 + q84
     let q112 := q111 + q59
     have q113 := OAI.NumberTheory.HeckeWeil.Money.payScale 1600000 100 (q112 + q108) (q85 + q108) q14 q109
     have q114 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q81 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1600000 _ _ q97 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1600000 q41 _ q107 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1600000 1600000 _)))
     have q115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q112 _ q114
     have q116 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q113 q115 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q13 100))
     have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q24 q58 q23 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ q21 q23
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q23)))
     let q118 := OAI.NumberTheory.HeckeWeil.Money.scale 3200000 (Real.log (q13 ^ 100))
     let q119 := q107 + q118
     let q120 := q97 + q119
     have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q81 + q120) _ q117
     let q122 := q21 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q23
     let q123 := q58 + q122
     have q124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q111 + q123) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q81 _ q120 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q80 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 _)))
     have q125 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q122 _ q58 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q21 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 _)))
     let q126 := OAI.NumberTheory.HeckeWeil.Money.scale 200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q80 + q120
     have q127 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ q125
     have q128 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q124 q127
     have q129 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q8 190000
     have q130 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q26) q129
     have q131 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q8 (190 * Param.A)
     have q132 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul 190 Param.A
     have q133 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 189
     have q134 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1999
     have q135 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q133 q134
     have q136 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 189 0 1999 0 379999 0 rfl
     have q137 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q135 q136
     have q138 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (Nat.cast 190 * Nat.cast 2000) _ q132 q137
     have q139 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8) q138
     have q140 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q8 379999
     have q141 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q139 q140
     have q142 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q131 q141
     have q143 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q142
     have q144 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q143
     have q145 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' q29
     have q146 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q144 q145
     have q147 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv _ _) q146
     have q148 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q147
     have q149 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q148 (defect_full _ h)
     have q150 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q130 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q149)
     have q151 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv q2 q3
     have q152 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q35 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q14 q14 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q14) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q14 _)) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)
     have q153 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q152 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q22 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ q14 q5)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q20 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q14 q5)))
     let q154 := q14 * 100
     have q155 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (q154 * q5) _ q151 q153
     have q156 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q155 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4)
     have q166 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q111 _ q123 q6 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q84 _ q110 q6
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q49 _ _ q6 q7)))
     let q167 := OAI.NumberTheory.HeckeWeil.Money.scale 38000000 q9 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q6
     let q168 := q110 + q167
     have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q168 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q58 _ q122 q18 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q19 _ _ q18
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q18)))
     have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ q169
     have q171 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q166 q170
     have q174 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q20
     have q179 := fun (q172 : 0 < q22) => have q177 := (fun (q173 : q20 ≤ 0) => have q175 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q174 q173 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q175 q172 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q177 :)
     let q184 := q168 + q123
     have q185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q184 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q81 _ q120 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q80 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 _)))
     have q186 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q185 q170
     have q187 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q14
     have q195 := fun (q188 : 0 < q20) (q189 : 0 ≤ q5) => have q193 := (fun (q190 : q14 ≤ 0) => have q191 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q189 q190 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q191 q188 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q193 :)
     have q196 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
     have q197 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q3) q196
     have q202 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q81 + (q98 + q119)) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 160000000 q168 _ q123 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 160000000 q110 q15 q167 q14
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 160000000 q14)))
     have q206 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q81 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q119 q98 q39 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q40 q107 q118 q39
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q39)))
     let q207 := q15 + q167
     have q208 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q207 + q123) _ q206
     have q209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q207 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q58 _ q122 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q19 q17
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q17)))
     have q210 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q81 + (q98 + (q40 + q118))) _ q209
     have q212 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q2 100
     have q213 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
     have q214 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr q154 _ q35 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q14 q14 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q14) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q14 _)) q213
     have q215 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q35 99
     have q216 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q214 q215
     have q217 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q154 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q212 q216
     have q218 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q217 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
     have q219 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q218 (@T_bounds X A l)
     have q222 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q81 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1600000 q42 _ q98 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1600000 q41 q118 q40 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1600000 1600000 _)))
     let q223 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q17 + q19
     let q224 := q223 + q122
     have q225 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q207 + q224) _ q222
     have q226 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q224 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1600000 q167 _ q15 q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1600000 _ q10 _ q9
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 38000000 1600000 q9)))
     have q227 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q100 _ q226
     have q236 := fun (q228 : 0 < q14) (q229 : 0 ≤ q13) => have q234 := (fun (q230 : q13 ≤ 0) => have q231 := (OAI.NumberTheory.HeckeWeil.Money.DB.logZero _ q229 q230 :); have q232 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q231 :);
       (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q228 q232 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q234 :)
     have q237 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q13
     have q238 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q237
     have q241 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X A.u) 100
     have q242 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q13 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q241 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q13 q13 _ _ q237 q213) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q13 99))
     have q243 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q242 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)
     have q244 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q243 (@And.left _ _ (@ParamV.P_bounds _))
     have q248 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q223 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ q21 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q23))
     let q249 := q15 + (q10 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q6)
     have q250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q249 _ q248
     have q251 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q32 + q99) _ q250
     have q252 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q29
     have q253 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q22
     have q261 := fun (q254 : 0 < q33) (q255 : 0 ≤ q8) => have q259 := (fun (q256 : q8 ≤ 0) => have q257 := (OAI.NumberTheory.HeckeWeil.Money.DB.powZero _ 399999 q255 q256 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q257 q254 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q259 :)
     let q263 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q33
     have q265 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q33
     have q270 := fun (q262 : 0 < q263) => have q268 := (fun (q264 : q33 ≤ 0) => have q266 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q265 q264 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q266 q262 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q268 :)
     have q277 := fun (q271 : 0 < q5) => have q275 := (fun (q272 : q3 ≤ 0) => have q273 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q3) q272 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q273 q271 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q275 :)
     have q285 := fun (q278 : 0 < q20) (q279 : 0 ≤ q14) => have q283 := (fun (q280 : q5 ≤ 0) => have q281 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q280 q279 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q281 q278 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q283 :)
     have q288 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
     have q289 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q8 (200 * Param.A)
     have q290 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul 200 Param.A
     have q291 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199
     have q292 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q291 q134
     have q293 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 199 0 1999 0 399999 0 rfl
     have q294 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q292 q293
     have q295 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (Nat.cast 200 * Nat.cast 2000) _ q290 q294
     have q296 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8) q295
     have q297 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q8 399999
     have q298 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q296 q297
     have q299 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q289 q298
     have q300 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q288 q299
     have q301 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q300
     have q302 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q301 (@And.right _ _ (@T_full X A l h))
     have q305 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q13 50
     have q306 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q305 q244
     have q313 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q29)
     let q314 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q22
     have q315 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q314 _ q313
     have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q29) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)
     have q317 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q314 _ q316
     have q323 := fun (q310 : q4 = q29) (q311 : q4 < q22) => have q318 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q315 q317 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q310) :); have q321 := (fun (q312 : q22 < q29) =>
       have q319 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q4 q22 q317 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q314 _ _ q22
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q22)) q311) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q22 q29 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q314 _ _ q22
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q22)) q315 q312) :); have q320 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q318 q319 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q320 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q321 :)
     have q327 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q32 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 99 _ q98 q42 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 99 _ q92 q37 q34
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 99 99 q34)))
     have q328 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q249 + (q223 + q24)) _ q327
     have q329 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q249 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 99 q223 _ q24 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 99 _ _ q19 q17
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 99 q17)))
     have q330 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q329
     have q337 := fun (q1 : ¬q2 / q3 ≤ q4) => have q157 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q156 q1 :); have q158 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q157 :);
       have q159 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q150 q158 :); have q160 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q159 :); have q161 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q160 :);
       have q162 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q121 q128 q161 :); have q163 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q116 q162 :); have q164 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q106 q163 :);
       have q165 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q78 q164 :); have q180 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q179 q159 :); have q181 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q180 :);
       have q182 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q181 :); have q183 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q127 q171 q182 :); have q198 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q195 q180 q197 :);
       have q199 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q187 q198 :); have q200 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q199 :); have q201 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q186
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ q184 q36 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q120 _ q81 q36 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q97 q98 q119 q36 q93)))
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q200) :); have q203 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 160000000 _) q202 q198 :);
       have q204 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q201 q203 :); have q205 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q183 q204 :); have q211 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q199 :);
       have q220 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q211 q219 :); have q221 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q208 q210 q220 :);
       have q239 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q236 q198 q238 :); have q240 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q239 :); have q245 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q240 q244 :);
       have q246 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q225 q227 q245 :); have q247 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q221 q246 :); have q286 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q285 q180
       (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q198) :); have q287 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q277 q286 :); have q303 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q287 q302 :);
       have q304 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q270 q303 :); have q307 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q261 q304 q306 :); have q308 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 380000 q307 :);
       have q309 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q26) q308 :); have q324 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q323 q149 q158 :);
       have q325 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q252 _ _ _ q253 q309 q324 :); have q326 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q100 _ q30
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q32 q81 q99 q30 q72)) q251 q325 :); have q331 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q304 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _
       (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q3 q33 q3 q299 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)) (@And.left _ _ (@T_full X A l h))) :);
       have q332 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q328 q330 q331 :); have q333 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q326 q332 :); have q334 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q247 q333 :);
       have q335 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q205 q334 :); have q336 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q165 q335 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q336 :)
     let q339 := q35 ^ 90
     let q340 := Real.log q339
     have q341 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 35491840 q340
     let q342 := q339⁻¹
     let q343 := Real.log q342
     let q344 := OAI.NumberTheory.HeckeWeil.Money.scale 35491840 q343
     have q345 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q344 _ q341
     have q346 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q345
     let q347 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200 q18
     let q348 := OAI.NumberTheory.HeckeWeil.Money.scale 3371724800 q36
     let q349 := q347 + q348
     have q350 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q349 _ q346
     let q351 := OAI.NumberTheory.HeckeWeil.Money.scale 13486899200000 q9
     let q352 := OAI.NumberTheory.HeckeWeil.Money.scale 1774592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + q351
     let q353 := q352 + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001179003225
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001322745177 (Real.log 1)))
     have q354 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q353 _ q350
     let q355 := OAI.NumberTheory.HeckeWeil.Money.scale 35491840 q30
     let q356 := OAI.NumberTheory.HeckeWeil.Money.scale 33717248 q34
     let q357 := Real.log q263
     let q358 := OAI.NumberTheory.HeckeWeil.Money.scale 33717248 q357
     let q359 := q358 + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001145285977 (Real.log (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q360 := q356 + q359
     let q361 : ℝ := Nat.cast q12.t
     let q362 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q361
     let q363 := Real.log q362
     let q364 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200 q363
     let q365 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log q361)
     let q366 := q364 + (q365 + OAI.NumberTheory.HeckeWeil.Money.scale 33717248 q39) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     let q367 := OAI.NumberTheory.HeckeWeil.Money.scale 35491840 q27 + q355 + q360 + q366
     have q368 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q367 _ q354
     let q369 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q340 + q344)
     have q370 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q369 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3194265600 q348 _ q347 q36 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3371724800 3194265600 q36))
     have q371 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q353 _ q370
     have q372 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q367 _ q371
     let q373 := q347 + OAI.NumberTheory.HeckeWeil.Money.scale 6565990400 q36
     have q374 := OAI.NumberTheory.HeckeWeil.Money.payScale 35491840 90 (q353 + (q349 + q369) + q367) (q353 + (q373 + q369) + q367) q36 q372
     have q375 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q368 q374 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q340 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q35 90))
     have q376 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 35491840 _ _ q367 q340 (@OAI.NumberTheory.HeckeWeil.Money.payRight 35491840 _ _ q353 q340
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 35491840 q369 _ q373 q340 q346)))
     have q377 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 35491840 35491840 q343
     let q378 := OAI.NumberTheory.HeckeWeil.Money.scale 35491840 q340
     have q379 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q378 _ q377
     have q380 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q379
     have q381 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q373 _ q380
     have q382 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q353 _ q381
     have q383 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q367 _ q382
     have q384 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q376 q383 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q343 _ (@Real.log_inv q339))
     have q385 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q375 q384
     have q386 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13486899200000 q9
     have q387 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1774592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ q386
     have q388 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001179003225
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001322745177
       (Real.log 1))) _ q387
     let q389 := q378 + OAI.NumberTheory.HeckeWeil.Money.scale 70983680 q343
     let q390 := OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q389
     let q391 := q373 + q390
     have q392 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q391 _ q388
     have q393 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q367 _ q392
     let q394 := OAI.NumberTheory.HeckeWeil.Money.scale 1774592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q9 + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001179003225
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001322745177
       (Real.log 1))) + q391
     let q395 := q353 + q391
     have q396 := OAI.NumberTheory.HeckeWeil.Money.payScale 35491840 380000 (q394 + q367) (q395 + q367) q9 q393
     have q397 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 35491840 35491840 q27
     have q398 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q355 _ q397
     have q399 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q360 _ q398
     have q400 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q366 _ q399
     have q401 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q394 _ q400
     have q402 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q396 q401 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q67)
     have q403 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 35491840 q30
     have q404 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 70983680 q27) _ q403
     have q405 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q360 _ q404
     have q406 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q366 _ q405
     have q407 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q394 _ q406
     let q408 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q30
     have q409 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q408 _ q397
     have q410 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q360 _ q409
     have q411 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q366 _ q410
     have q412 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q394 _ q411
     have q413 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q412
     have q414 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (Real.log_inv q26)
     have q415 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q407 q413 q414
     let q416 := OAI.NumberTheory.HeckeWeil.Money.scale 35491840 q27 + q408
     have q417 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q416 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 33717248 _ q356 q359 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 33717248 q34))
     have q418 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q366 _ q417
     have q419 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q394 _ q418
     have q420 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q89
     have q421 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q419 (@OAI.NumberTheory.HeckeWeil.Money.payScale 33717248 400000 _ _ q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13486899200000 q394 q395 _ q9 q392)) q420
     have q422 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q415 q421
     have q423 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q402 q422
     have q424 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q385 q423
     have q425 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q353 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3371724800 _ q373 q390 q36 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3371724800 _ _ q347 q36
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3194265600 3371724800 q36)))
     let q426 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q34
     let q427 := q416 + (q426 + q359)
     let q428 := q427 + q366
     have q429 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q428 _ q425
     let q430 := OAI.NumberTheory.HeckeWeil.Money.scale 3194265600 q36
     let q431 := q347 + q430
     let q432 := q431 + q390
     let q433 := q353 + q432
     have q434 := OAI.NumberTheory.HeckeWeil.Money.payScale 33717248 100 (q433 + q428) (q395 + q428) q36 q429
     have q435 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 33717248 _ _ q364 q39 (@OAI.NumberTheory.HeckeWeil.Money.payRight 33717248 _ _ q365 q39 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 33717248 33717248 q39)))
     have q436 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q427 _ q435
     have q437 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q433 _ q436
     have q438 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q434 q437 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q104)
     have q439 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1774592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q440 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q351 _ q439
     have q441 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001179003225
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001322745177
       (Real.log 1))) _ q440
     have q442 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q432 _ q441
     let q443 := OAI.NumberTheory.HeckeWeil.Money.scale 67434496 q39
     let q444 := q365 + q443
     let q445 := q364 + q444
     let q446 := q445 + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     let q447 := q427 + q446
     have q448 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q447 _ q442
     let q449 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q351
     let q450 := q449 + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001179003225
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001322745177
       (Real.log 1))) + q432
     let q451 := q450 + q447
     have q452 := OAI.NumberTheory.HeckeWeil.Money.payScale 177459200 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q451 (q433 + q447) 1 q448
     have q453 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200 177459200 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q454 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001179003225 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001322745177 (Real.log 1)) _ q453
     have q455 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q449 _ q454
     have q456 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q432 _ q455
     have q457 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q447 _ q456
     have q458 := OAI.NumberTheory.HeckeWeil.Money.payScale 177459200 1 q451 (q449 + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001179003225
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001322745177
       (Real.log 1))) + q432 + q447) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q457
     have q459 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q452 q458 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
       (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have q460 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200 177459200 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q461 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q460
     have q462 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q445 _ q461
     have q463 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q427 _ q462
     have q464 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q450 _ q463
     have q465 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q457 q464 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
     have q466 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q459 q465
     have q467 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q438 q466
     have q468 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001322745177 354918400 (Real.log 1)
     have q469 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001179003225 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q468
     have q470 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q469
     have q471 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q449 _ q470
     have q472 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q432 _ q471
     have q473 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q427 + (q445 + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q472
     have q474 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ Real.log_one
     have q475 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 354918400 _) q473 q474
     have q476 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q477 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q476
     have q478 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q477
     have q479 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q445 _ q478
     have q480 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q427 _ q479
     let q481 := q449 + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001179003225
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001677663577 (Real.log 1)))
     let q482 := q481 + q432
     have q483 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q482 _ q480
     let q484 := q427 + (q445 + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q485 := OAI.NumberTheory.HeckeWeil.Money.payScale 177459200 1 (q482 + q484) (q482 + (q427 + (q445 + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q483
     have q486 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
     have q487 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q486
     have q488 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q487
     have q489 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q445 _ q488
     have q490 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q427 _ q489
     have q491 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q482 _ q490
     have q492 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q485 q491
     have q493 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q481 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200 q390 _ q431 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200 _ _ q389 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200 177459200 _)))
     have q494 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _ q493
     have q495 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q492 q494 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
     have q496 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000824084825 354918400 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q497 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500204377 (Real.log 1)) _ q496
     have q498 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q497
     have q499 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q449 _ q498
     let q500 := OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q389
     let q501 := q431 + q500
     have q502 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q501 _ q499
     have q503 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _ q502
     let q504 := q449 + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000824084825
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500204377
       (Real.log 1))) + q501
     have q505 := OAI.NumberTheory.HeckeWeil.Money.payScale 177459200 2 (q504 + q484) (q449 + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001179003225
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500204377
       (Real.log 1))) + q501 + q484) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q503
     have q506 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500204377 177459200 (Real.log 1)
     have q507 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001179003225 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q506
     have q508 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q507
     have q509 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q449 _ q508
     have q510 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q501 _ q509
     have q511 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _ q510
     have q512 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q505 q511
     have q513 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q486
     have q514 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q513
     have q515 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q445 _ q514
     have q516 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q427 _ q515
     have q517 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q504 _ q516
     have q518 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q512 q517 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
     have q519 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q495 q518
     have q520 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q475 q519
     have q521 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q467 q520
     have q522 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q424 q521
     have q523 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 33717248 q357
     have q524 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001145285977 (Real.log (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q523
     have q525 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q426 _ q524
     have q526 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q416 _ q525
     let q527 := q445 + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     have q528 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q527 _ q526
     have q529 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q504 _ q528
     have q530 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000824084825 33717248 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q531 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500204377 (Real.log 1)) _ q530
     have q532 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q531
     have q533 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q449 _ q532
     have q534 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q501 _ q533
     let q535 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q357
     let q536 := q535 + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001145285977 (Real.log (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q537 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q416 + (q426 + q536) + q527) _ q534
     have q538 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q527 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 33717248 _ _ q416 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 33717248 q426 q356 q536 q34
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 33717248 q34)))
     let q539 := q449 + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000857802073
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500204377 (Real.log 1)))
     let q540 := q539 + q501
     have q541 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q540 _ q538
     have q542 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q537 q541
     have q543 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
     have q544 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q361 q543
     have q545 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q12.t
     have q546 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q545 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q361 q361 q288 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q361)))
     have q547 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q237 q546
     have q548 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q547 (Param.r_eq q12)
     have q549 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q544 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q548)
     have q550 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q549
     have q551 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q550 q244
     have q552 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 400000 q551
     have q553 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q265 q552
     have q554 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q553
     have q555 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q554
     have q556 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q529 q542 q555
     have q557 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q416 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200 _ q536 q356 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200 _ _ q535 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000967826777 177459200 _)))
     let q558 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q361) + q443
     have q559 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q364 + q558 + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _ q557
     have q560 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q540 _ q559
     have q561 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q364 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200 _ q365 q443 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200 _))
     have q562 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q561
     have q563 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q416 + (q356 + q536)) _ q562
     have q564 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q540 _ q563
     have q565 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q560 q564
     have q566 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200 q364 _ q558 q363 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200 177459200 q363))
     let q567 := q416 + (q356 + (q535 + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000967826777 (Real.log (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))))
     have q568 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q567 _ q566
     have q569 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q540 _ q568
     have q579 := fun (q570 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q571 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q573 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q570 :);
       have q574 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q571 :); have q577 := (fun (q572 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q575 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q574
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _))
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q572) :); have q576 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q573 q575 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q576 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q577 :)
     have q580 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q579 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q581 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
     have q582 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
     have q583 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q584 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
     have q585 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q584 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) q213) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q586 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q582 q585
     have q587 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q586 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
     have q588 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q581 q587
     have q589 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q588
     have q590 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q361
     have q591 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q589 q590
     have q592 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q591 (Param.t_big q12)
     have q593 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q592
     have q594 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q580 q593
     have q595 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q594
     have q596 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q565 q569 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q595)
     have q597 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q556 q596
     have q598 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q599 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q389 _ q598
     let q600 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q18
     have q601 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q600 + q430) _ q599
     have q602 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q539 _ q601
     let q603 := OAI.NumberTheory.HeckeWeil.Money.scale 354918400 q363
     let q604 := q603 + q558
     let q605 := q567 + (q604 + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q606 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q605 _ q602
     have q607 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200 q18
     have q608 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q430 _ q607
     have q609 := OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200 (q600 + q430) q431 q500 q18 q608
     have q610 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q539 _ q609
     have q611 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q605 _ q610
     have q612 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q606 q611
     have q613 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3194265600 177459200 q36
     have q614 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q600 _ q613
     have q615 := OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200 (q600 + q430) (q600 + q348) q390 q36 q614
     have q616 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q539 _ q615
     have q617 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q605 _ q616
     let q619 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q35
     let q620 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q14
     let q622 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q361)
     let q626 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q622
     let q627 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q362 + q626
     let q628 := q110 + q619 + q627
     let q629 := q620 + q619 + q627
     have q630 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q628 q629 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q110 q620 q619 q14
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q14)))
     let q631 := q110 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q35
     have q632 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q628 (q631 + q627) q35 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q627 q35 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q619 _ q110 q35
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q35)))
     have q634 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q362
     have q635 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q626 _ q634
     have q636 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q631 _ q635
     have q637 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q622
     let q638 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q362
     have q639 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q638 _ q637
     have q640 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q631 _ q639
     have q644 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q620 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q35)
     have q645 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q627 _ q644
     have q652 := fun (q618 : q619 = q620) (q621 : q622 = q362) (q623 : q622 ≤ q14) (q624 : 0 < q362) => have q633 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q630 q632 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q618) :);
       have q641 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q636 q640 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q621) :); have q642 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q633 q641 :);
       have q643 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q640 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q631 _ _ q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q110 q620 _ q14
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q14))) q623 :); have q650 := (fun (q625 : q35 ≤ 0) => have q646 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q645 (OAI.NumberTheory.HeckeWeil.Money.payZero 1 q629) q625 :);
       have q647 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q362 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q627 _ q362 q635) q624) q646 :); have q648 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q643 q647 :); have q649 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q642 q648 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q649 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q650 :)
     have q653 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q14
     have q654 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q361 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q655 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q654 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q543)
     have q656 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q652 q653 q655 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q13 q544 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q548)) q594
     have q657 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q656
     have q658 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q612 q617 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q657)
     have q659 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 857802073 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q660 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500204377 (Real.log 1)) _ q659
     have q661 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q660
     have q662 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q449 _ q661
     let q663 := q600 + q348 + q390
     have q664 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q663 _ q662
     have q665 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q605 _ q664
     let q666 := q449 + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 857802073 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500204377 (Real.log 1))) + q663 + q605
     have q667 := OAI.NumberTheory.HeckeWeil.Money.payScale 256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q666 (q539 + q663 + q605) (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q665
     let q668 := q352 + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 857802073 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500204377 (Real.log 1))) + q663 + q605
     have q669 := OAI.NumberTheory.HeckeWeil.Money.payScale 256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q666 q668 1
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1774592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q605 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1774592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q663 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1774592000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q449 q352 _ _ q440)))
     have q670 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q667 q669 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q671 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 33717248 824084825 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q672 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500204377 (Real.log 1)) _ q671
     have q673 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q672
     have q674 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q352 _ q673
     have q675 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q663 _ q674
     have q676 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q605 _ q675
     let q677 := q352 + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 33717248 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500204377 (Real.log 1))) + q663
     let q678 := q677 + q605
     have q679 := OAI.NumberTheory.HeckeWeil.Money.payScale 43325 19021 q678 q668 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q676
     have q680 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q476
     have q681 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q680
     have q682 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q604 _ q681
     have q683 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q567 _ q682
     have q684 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q677 _ q683
     have q685 := OAI.NumberTheory.HeckeWeil.Money.payScale 43325 4096 q678 (q677 + (q567 + (q604 + (OAI.NumberTheory.HeckeWeil.Money.scale 354918400 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q684
     have q686 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
     have q687 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q679 q685 q686
     have q688 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q670 q687
     have q689 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q658 q688
     have q690 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q597 q689
     have q691 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q603 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200 _ q365 q443 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177459200 _))
     have q692 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q691
     have q693 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q567 _ q692
     have q694 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q677 _ q693
     have q695 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200 _ _ q677 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200 _ _ q567 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200 _ _ q604 _ q461))) q694 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q361 (@Real.exp_pos _) q592)
     have q696 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000967826777 (Real.log (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q697 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q535 _ q696
     have q698 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q356 _ q697
     have q699 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q416 _ q698
     let q700 := q603 + q444 + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     have q701 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q700 _ q699
     have q702 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q677 _ q701
     have q703 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500204377 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000967826777
       (Real.log 1)
     have q704 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 33717248 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q703
     have q705 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q704
     have q706 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q352 _ q705
     have q707 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q663 _ q706
     let q708 := q416 + (q356 + (q535 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))))
     have q709 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q708 + q700) _ q707
     have q710 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q720 := fun (q711 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q712 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q714 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) q711 :);
       have q715 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) q712 :); have q718 := (fun (q713 : 1 ≤ Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q716 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q715
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) q713) :); have q717 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q714 q716 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q717 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q718 :)
     have q721 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q720 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q722 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q710 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) q580 q721
     have q723 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q702 q709 q722
     have q724 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 177459200 177459200 q363
     have q725 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q444 _ q724
     have q726 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q725
     have q727 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q708 _ q726
     let q728 := q352 + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 33717248 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 5120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002468031154 (Real.log 1)))
     have q729 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q728 + q663) _ q727
     have q730 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q708 + q446) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 177459200 q663 _ q728 q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200 _ q349 q390 q18
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177459200 q600 q347 q348 q18 q607)))
     have q731 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q362
     have q732 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q14
     have q736 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q362
     have q737 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q622) _ q736
     have q738 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q14) _ q737
     have q739 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q622
     have q740 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q638 _ q739
     have q741 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q14) _ q740
     have q747 := fun (q733 : q622 = q362) (q734 : q622 ≤ q14) => have q742 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q738 q741 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q733) :); have q745 := (fun (q735 : q14 < q362) =>
       have q743 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q622 q14 q741 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q14
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q14)) q734) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q14 q362 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q14
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q14)) q738 q735) :); have q744 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q742 q743 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q744 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q745 :)
     have q748 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q747 q655 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q13 q544 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q548))
     have q749 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q731 _ _ _ q732 q594 q748
     have q750 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q729 q730 q749
     have q751 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q723 q750
     have q752 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q695 q751
     have q753 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q523
     have q754 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q356 _ q753
     have q755 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q416 _ q754
     have q756 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q366 _ q755
     let q757 := q349 + q390
     have q758 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q728 + q757) _ q756
     have q759 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q38
     have q760 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q263
     have q761 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q656
     let q765 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q263
     have q766 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q765 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q38)
     have q767 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3) _ q766
     let q768 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q38
     have q769 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q765 + q768) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)
     have q771 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q263
     have q772 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q768 _ q771
     have q773 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q3) _ q772
     have q774 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q263) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q38)
     have q775 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q3) _ q774
     have q781 := fun (q762 : q38 ≤ q3) (q763 : q3 ≤ q263) => have q770 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q767 q769 q762 :); have q779 := (fun (q764 : q263 < q38) =>
       have q776 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q773 q775 q764 :); have q777 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q776 (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q3 q263
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q263
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q765 _ q263 q771)) q763) :); have q778 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q770 q777 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q778 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q779 :)
     have q782 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q781 q219 q302
     have q783 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q759 _ _ _ q760 q761 q782
     have q784 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 33717248 _ _ _ q39 (@OAI.NumberTheory.HeckeWeil.Money.payRight 33717248 q366 q446 q708 q39 q435)) q758 q783
     have q785 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001322745177 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001145285977
       (Real.log 1)
     have q786 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 33717248 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q785
     have q787 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q786
     have q788 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q352 _ q787
     have q789 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q757 _ q788
     let q790 := q416 + (q356 + (q358 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) + q366
     have q791 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q790 _ q789
     have q792 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 33717248 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001145285977 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q793 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001322745177 (Real.log 1)) _ q792
     have q794 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q793
     have q795 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q352 _ q794
     have q796 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q757 _ q795
     have q797 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q790 _ q796
     let q798 := q353 + q757
     have q799 := OAI.NumberTheory.HeckeWeil.Money.payScale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001145285977 1 (q352 + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 33717248 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001322745177 (Real.log 1))) + q757 + q790)
       (q798 + q790) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q797
     have q800 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q416 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001145285977 _ q359 q356 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001145285977 _ _ q358 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001145285977 _)))
     have q801 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q366 _ q800
     have q802 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q798 _ q801
     have q803 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q799 q802
     have q804 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q710 1
     have q810 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
     have q811 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q810
     have q817 := fun (q805 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q806 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q808 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) q805 :);
       have q809 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) q806 :); have q815 := (fun (q807 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
       have q812 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) q811 q807 :); have q813 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q809 q812 :); have q814 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q808 q813 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q814 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q815 :)
     have q818 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q817 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q819 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q804 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q818
     have q820 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q791 q803 q819
     have q821 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q353 + (q349 + (OAI.NumberTheory.HeckeWeil.Money.scale 177459200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + (q378 + q344)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 35491840 _ _ q366 q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 35491840 q416 _ q360 q30 (@OAI.NumberTheory.HeckeWeil.Money.payRight 35491840 q408 q355 _ q30 q403)))
     have q822 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q342
     have q823 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 90 q656
     have q824 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q339) q823
     let q829 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q342
     have q830 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q829 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q29) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q4)
     have q831 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q829 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q29)
     have q832 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q4) _ q831
     have q834 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q342
     have q835 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q29) _ q834
     have q836 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q4) _ q835
     have q837 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q342 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q29) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q4)
     have q843 := fun (q825 : q4 = q29) (q826 : q342 < q4) => have q828 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q825 :); have q833 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q830 q832 q828 :);
       have q838 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q836 q837 q826 :); have q841 := (fun (q827 : q29 < q342) => have q839 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q838
       (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q29 q342 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q29 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q29 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q29)))
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q342 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q829 _ q342 q834)) q827) :); have q840 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q833 q839 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q840 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q841 :)
     have q844 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv 1 (q2 ^ 90 :)
     have q845 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q2 90
     have q846 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 89
     have q847 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr q154 _ q35 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q14 q14 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q14) q213) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q14 _)) q846
     have q848 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q35 89
     have q849 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q847 q848
     have q850 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q154 (Nat.cast (OfNat.ofNat (nat_lit 90)))) _ q845 q849
     have q851 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q850
     have q852 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q851
     have q853 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' q342
     have q854 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q852 q853
     have q855 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q844 q854
     have q856 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q855
     have q867 := fun (q338 : (¬q4 ≤ 1 / q2 ^ 90 :)) => have q857 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q856 q338 :); have q858 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q857 :);
       have q859 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q843 q149 q858 :); have q860 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q822 _ _ _ q252 q824 q859 :);
       have q861 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 35491840 _ q798 _ q343 (@OAI.NumberTheory.HeckeWeil.Money.payRight 35491840 _ q757 q353 q343
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 35491840 _ q390 q349 q343 q380))) q821 q860 :); have q862 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q820 q861 :);
       have q863 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q784 q862 :); have q864 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q752 q863 :); have q865 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q690 q864 :);
       have q866 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q522 q865 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q866 :)
     exact And.intro (Classical.byContradiction q337) (Classical.byContradiction q867))
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := ParamV.L A.u
     let q3 : ℝ := Nat.cast (T A l)
     let q4 := defect A l
     let q5 := q3⁻¹
     let q6 := Real.log q5
     have q7 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q6
     have q8 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log 1)) _ q7
     have q9 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q8
     have q10 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q9
     let q11 := A.u.base
     let q12 := Real.log (Nat.cast (Param.r q11))
     let q13 := Real.log q12
     let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 409600000 q13
     let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log q3) + q14
     let q16 := q5 * q12
     let q17 := Real.log q16
     let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q17
     let q19 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q16
     let q20 := Real.log q19
     let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q20
     let q22 := q18 + (q21 + OAI.NumberTheory.HeckeWeil.Money.scale 409600000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)))
     let q23 := q15 + q22
     have q24 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q10
     let q25 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q12
     let q26 := Real.log q25
     let q27 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000000 q26
     let q28 := q25 ^ 90
     let q29 := Real.log q28
     let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q29
     let q31 := q27 + q30
     let q32 := q28⁻¹
     let q33 := Real.log q32
     let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q33
     let q35 : ℝ := Nat.cast q11.t
     let q36 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q35
     let q37 := Real.log q36
     let q38 := OAI.NumberTheory.HeckeWeil.Money.scale 368640000 q37
     let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q38
     let q40 := q34 + q39
     let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log q35)
     let q42 := Real.log (q25 ^ 100)
     let q43 := q41 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q42 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     let q44 := q31 + q40 + q43
     have q45 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q24
     let q46 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q6
     let q47 := OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log 1) + q46)
     let q48 := OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q47
     have q49 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q48 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q15 q22 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q14 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 _)))
     have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q49
     have q51 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q50
     have q52 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (Real.log_inv q3)
     have q53 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q45 q51 q52
     have q54 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q31 q40 q29 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q30 q27 q29
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q29)))
     let q55 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q3)
     let q56 := q55 + q14
     let q57 := q56 + q22
     let q58 := q48 + q57
     have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _ q54
     have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000000 3686400000 q26
     let q61 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q29
     have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q61 _ q60
     have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q40 _ q62
     have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q63
     have q65 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _ q64
     let q66 := OAI.NumberTheory.HeckeWeil.Money.scale 7782400000 q26
     have q67 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 90 (q58 + (q27 + q61 + q40 + q43)) (q58 + (q66 + q61 + q40 + q43)) q26 q65
     have q68 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q59 q67 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q29 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q25 90))
     have q69 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q53 q68
     have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q40 q29 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q61 q30 q66 q29
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q29)))
     have q71 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _ q70
     have q72 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q71
     let q73 := q66 + q30
     have q74 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q73 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q34 _ q39 q33 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q33))
     have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q74
     have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _ q75
     have q77 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q72 q76 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q33 _ (@Real.log_inv q28))
     let q78 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q33
     let q79 := q78 + q39
     have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q79 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000000 _ q66 q30 q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3686400000 4096000000 q26))
     have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q80
     have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _ q81
     let q83 := OAI.NumberTheory.HeckeWeil.Money.scale 3686400000 q26 + q30 + q79
     have q84 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 100 (q58 + (q83 + q43)) (q58 + (q73 + q79 + q43)) q26 q82
     have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q41 q42 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q42))
     have q86 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q83 _ q85
     have q87 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _ q86
     have q88 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q84 q87 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q42 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q25 100))
     have q89 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 3686400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q89
     have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q47 _ q90
     have q92 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q57 _ q91
     let q93 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q42
     let q94 := q41 + q93
     let q95 := q83 + (q94 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q95 _ q92
     let q97 := OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q47 + q57
     let q98 := q97 + q95
     have q99 := OAI.NumberTheory.HeckeWeil.Money.payScale 368640000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q98 (q58 + q95) 1 q96
     have q100 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 368640000 368640000 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1) _ q100
     have q102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q47 _ q101
     have q103 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q57 _ q102
     have q104 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q95 _ q103
     have q105 := OAI.NumberTheory.HeckeWeil.Money.payScale 368640000 1 q98
       (OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 737280000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q47 + q57 + q95)
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q104
     have q106 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q99 q105 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
       (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have q107 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q88 q106
     have q108 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q77 q107
     have q109 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q69 q108
     have q110 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 368640000 368640000 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q110
     have q112 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q94 _ q111
     have q113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q83 _ q112
     have q114 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q97 _ q113
     have q115 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q104 q114 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
     have q116 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 737280000 737280000 (Real.log 1)
     have q117 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q46 _ q116
     have q118 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q117
     have q119 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q118
     have q120 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q57 _ q119
     have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q83 + (q94 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q120
     have q122 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ Real.log_one
     have q123 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 737280000 _) q121 q122
     have q124 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q115 q123
     have q125 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q125
     have q127 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q126
     have q128 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q94 _ q127
     have q129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q83 _ q128
     let q130 := OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 1474560000 (Real.log 1) + q46))
     let q131 := q130 + q57
     have q132 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q129
     let q133 := q83 + (q94 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q134 := OAI.NumberTheory.HeckeWeil.Money.payScale 368640000 1 (q131 + q133) (q131 + (q83 + (q94 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q132
     have q135 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
     have q136 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q135
     have q137 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q136
     have q138 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q94 _ q137
     have q139 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q83 _ q138
     have q140 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q139
     have q141 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q134 q140
     have q142 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600000 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q21 _ q142
     have q144 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q143
     have q145 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q56 _ q144
     have q146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q130 _ q145
     have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q133 _ q146
     have q148 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q141 q147 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
     have q149 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000 737280000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q150 := OAI.NumberTheory.HeckeWeil.Money.scale 1105920000 (Real.log 1) + q46
     have q151 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q150 _ q149
     have q152 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q151
     let q153 := q56 + (q18 + (q21 + OAI.NumberTheory.HeckeWeil.Money.scale 778240000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))))
     have q154 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q153 _ q152
     have q155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q133 _ q154
     let q156 := OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q150)
     let q157 := q156 + q153
     have q158 := OAI.NumberTheory.HeckeWeil.Money.payScale 368640000 2 (q157 + q133)
       (OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q150) + q153 + q133) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q155
     have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1105920000 368640000 (Real.log 1)
     have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q46 _ q159
     have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q160
     have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q161
     have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q153 _ q162
     have q164 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q133 _ q163
     have q165 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q158 q164
     have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q135
     have q167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q166
     have q168 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q94 _ q167
     have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q83 _ q168
     have q170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q157 _ q169
     have q171 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q165 q170 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
     have q172 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q20
     have q173 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 778240000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q172
     have q174 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q173
     have q175 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q56 _ q174
     have q176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q156 _ q175
     let q177 := q94 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     let q178 := q83 + q177
     have q179 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q178 _ q176
     have q180 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 778240000 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     let q181 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q20
     have q182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q181 _ q180
     have q183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q182
     have q184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q56 _ q183
     have q185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q156 _ q184
     have q186 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q178 _ q185
     have q187 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q17
     let q188 := q181 + OAI.NumberTheory.HeckeWeil.Money.scale 819200000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q189 := OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q18 (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q17) q188 q17 q187
     have q190 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q56 _ q189
     have q191 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q156 _ q190
     have q192 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q178 _ q191
     have q193 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q186 q192
     have q194 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q25 45
     have q195 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q28) q194
     have q196 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv 1 (q2 ^ 90 :)
     have q197 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q2 90
     have q198 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 89
     have q199 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q12 q12 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q12) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q12 _)) q198
     have q200 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q25 89
     have q201 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q199 q200
     let q202 := q12 * 100
     have q203 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q202 (Nat.cast (OfNat.ofNat (nat_lit 90)))) _ q197 q201
     have q204 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q203
     have q205 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q204
     have q206 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' q32
     have q207 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q205 q206
     have q208 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q196 q207
     have q209 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q208
     have q210 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q209 (defect_coarse _ h)
     have q211 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q195 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q210)
     have q212 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv q2 q3
     have q213 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr q202 _ q25 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q12 q12 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q12) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q12 _)) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)
     have q214 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q213 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q19 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ q12 q5)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q16 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q12 q5)))
     have q215 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (q202 * q5) _ q212 q214
     have q216 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q215 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4)
     have q227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1105920000 (Real.log 1)) _ q7
     have q228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q227
     have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q228
     let q230 := q18 + q188
     have q231 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q56 + q230) _ q229
     have q232 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q178 _ q231
     have q233 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600000 40960000 q13
     have q234 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q55 _ q233
     have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q230 _ q234
     let q236 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q6
     let q237 := OAI.NumberTheory.HeckeWeil.Money.scale 1105920000 (Real.log 1) + q236
     let q238 := OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q237
     let q239 := OAI.NumberTheory.HeckeWeil.Money.scale 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q238
     have q240 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q239 _ q235
     have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q178 _ q240
     have q242 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q232 q241
     have q245 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q16
     have q250 := fun (q243 : 0 < q19) => have q248 := (fun (q244 : q16 ≤ 0) => have q246 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q245 q244 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q246 q243 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q248 :)
     have q255 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 409600000 409600000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q181 _ q255
     have q257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q256
     let q258 := q55 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q13
     have q259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q258 _ q257
     have q260 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q239 _ q259
     have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q178 _ q260
     have q262 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 409600000 q13
     have q263 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q55 _ q262
     have q264 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q230 _ q263
     have q265 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q239 _ q264
     have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q178 _ q265
     have q267 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q261 q266
     have q268 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600000 _ q31 q79 q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600000 _ q27 q30 q26
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3686400000 409600000 q26)))
     let q269 := q18 + (q181 + OAI.NumberTheory.HeckeWeil.Money.scale 409600000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)))
     let q270 := q258 + q269
     let q271 := q239 + q270
     have q272 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q271 _ q268
     have q273 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q12
     have q281 := fun (q274 : 0 < q16) (q275 : 0 ≤ q5) => have q279 := (fun (q276 : q12 ≤ 0) => have q277 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q275 q276 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q277 q274 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q279 :)
     have q282 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
     have q283 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q3) q282
     have q289 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ q39 q78 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 _ _ q38 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 _)))
     let q290 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q35) + q93
     let q291 := q290 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     have q292 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q291 _ q289
     have q293 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q271 _ q292
     have q294 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 _ q41 q93 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 _))
     have q295 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q31 + q79) _ q294
     have q296 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q271 _ q295
     have q297 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q293 q296
     have q298 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 368640000 368640000 q37
     have q299 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q298
     have q300 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q78 _ q299
     have q301 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q300
     have q302 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q291 _ q301
     have q303 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q271 _ q302
     let q305 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q35)
     have q310 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q305
     have q311 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q36) _ q310
     let q312 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q12
     have q313 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q312 _ q311
     have q314 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q305) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q36)
     have q315 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q312 _ q314
     have q322 := fun (q304 : q305 = q36) (q306 : 0 < q12) (q307 : q12 ≤ q305) => have q309 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q304 :); have q316 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q313 q315 q309 :);
       have q317 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q316 (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q12 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q312 _ _ q12
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q12)) q306) :); have q320 := (fun (q308 : q36 ≤ 0) => have q318 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q36 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q36 q314) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q308) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q12 q305 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q312 _ _ q12
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q12)) q313 q307) :); have q319 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q317 q318 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q319 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q320 :)
     have q323 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q35 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q324 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
     have q325 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q323 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q324)
     have q326 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q35 q324
     have q327 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r q11))
     have q328 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q11.t
     have q329 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q328 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q35 q35 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q35)))
     have q330 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q327 q329
     have q331 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q330 (Param.r_eq q11)
     have q332 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q326 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q331)
     have q333 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q332 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q331)
     have q337 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25550438400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1
     have q338 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q337
     have q339 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q238 _ q338
     have q340 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q270 _ q339
     let q341 := q31 + (q78 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 737280000 q37))
     let q342 := q341 + q291
     have q343 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q342 _ q340
     let q344 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q238 + q270 + q342
     have q345 := OAI.NumberTheory.HeckeWeil.Money.payScale 3686400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001186682148 6931 q344 (q271 + q342) 1 q343
     have q346 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q347 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q237 _ q346
     have q348 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q347
     have q349 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q270 _ q348
     have q350 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q342 _ q349
     let q351 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 73728000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023733642960000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q237) + q270 + q342
     have q352 := OAI.NumberTheory.HeckeWeil.Money.payScale 3686400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001186682148 10000 q344 q351 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q350
     have q353 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q345 q352 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
     have q354 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011868533370000 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011865109590000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q355 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q237 _ q354
     have q356 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q355
     have q357 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q270 _ q356
     have q358 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q342 _ q357
     let q359 := OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011868533370000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q237
     let q360 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q359 + q270 + q342
     have q361 := OAI.NumberTheory.HeckeWeil.Money.payScale 3686400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001186510959 10000 q360 q351 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q358
     have q362 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1
     have q363 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q362
     have q364 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q359 _ q363
     have q365 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q270 _ q364
     have q366 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q342 _ q365
     let q367 := OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q359 + q270 + q342
     have q368 := OAI.NumberTheory.HeckeWeil.Money.payScale 3686400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001186510959 6932 q360 q367 1 q366
     have q369 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q361 q368 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q370 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q353 q369
     have q373 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000 1711890000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q374 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q237 _ q373
     have q375 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q374
     have q376 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q270 _ q375
     have q377 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q342 _ q376
     let q378 := OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q238
     let q379 := q378 + q270
     let q380 := q379 + q342
     have q381 := OAI.NumberTheory.HeckeWeil.Money.payScale 90000 19021 q380 q367 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q377
     have q382 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q125
     have q383 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q382
     have q384 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q290 _ q383
     have q385 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q341 _ q384
     have q386 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q379 _ q385
     have q387 := OAI.NumberTheory.HeckeWeil.Money.payScale 90000 4096 q380 (q379 + (q341 + (q290 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q386
     have q388 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
     have q389 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q381 q387 q388
     have q390 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (Real.exp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 _ q41 q93 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 _))
     have q391 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q341 _ q390
     have q392 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q379 _ q391
     have q393 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
     have q394 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
     have q395 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q396 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
     have q397 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q396 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q398 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q394 q397
     have q399 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q398 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
     have q400 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q393 q399
     have q401 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q400
     have q402 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q35
     have q403 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q401 q402
     have q404 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q403 (Param.t_big q11)
     have q405 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q404
     have q406 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q379 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q341 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q290 _ q111))) q392 q405
     have q407 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q378 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q258 _ q269 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q55 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 _)))
     have q408 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q341 + q43) _ q407
     have q410 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q2 100
     have q411 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
     have q412 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr q202 _ q25 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q12 q12 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q12) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q12 _)) q411
     have q413 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q25 99
     have q414 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q412 q413
     have q415 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q202 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q410 q414
     have q416 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q415 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
     have q417 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q416 (@T_bounds X A l)
     have q422 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q378 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 _ q15 q269 q13 (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ q14 _ q13
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 368640000 q13)))
     let q423 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q38
     have q424 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q31 + (q78 + q423) + q43) _ q422
     have q425 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q36
     have q426 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q12
     have q430 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q305) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q36)
     have q431 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q312 _ q430
     have q432 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q305
     have q433 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q36) _ q432
     have q434 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q312 _ q433
     have q440 := fun (q427 : q305 = q36) (q428 : q305 ≤ q12) => have q435 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q431 q434 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q427) :); have q438 := (fun (q429 : q12 < q36) =>
       have q436 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q305 q12 q434 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q312 _ _ q12
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q12)) q428) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q12 q36 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q312 _ _ q12
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q12)) q431 q429) :); have q437 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q435 q436 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q437 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q438 :)
     have q441 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q440 q325 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q326 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q331))
     have q444 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q31 q33 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q34 q78 q423 q33
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q33)))
     have q445 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q378 + (q15 + q269)) _ q444
     have q446 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 409600000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q172
     have q447 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q446
     have q448 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q15 _ q447
     have q449 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q378 _ q448
     let q450 := q31 + (q34 + q423) + q43
     have q451 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q450 _ q449
     have q452 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q32
     have q453 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q19
     have q459 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q32)
     let q460 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q19
     have q461 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q460 _ q459
     have q462 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q32) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)
     have q463 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q460 _ q462
     have q469 := fun (q456 : q4 = q32) (q457 : q4 < q19) => have q464 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q461 q463 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q456) :); have q467 := (fun (q458 : q19 < q32) =>
       have q465 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q4 q19 q463 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q460 _ _ q19
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q19)) q457) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q19 q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q460 _ _ q19
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q19)) q461 q458) :); have q466 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q464 q465 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q466 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q467 :)
     have q473 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 737280000 368640000 (Real.log 1)
     have q474 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q236 _ q473
     let q475 := OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (Real.log 1) + q236
     have q476 := OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 q475 q237 (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (Real.log 1) q474
     have q477 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q476
     have q478 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q477
     have q479 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q450 _ q478
     have q480 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q475 _ q149
     have q481 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q480
     have q482 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q481
     have q483 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q450 _ q482
     let q484 := OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011867558760000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q475) + q23
     have q485 := OAI.NumberTheory.HeckeWeil.Money.payScale 368640000 2
       (OAI.NumberTheory.HeckeWeil.Money.scale 25554124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008224893967788 1 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 36864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011866821480000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q475) + q23 + q450) (q484 + q450) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q483
     have q486 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q487 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q486
     have q488 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ q487
     have q489 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q488
     have q490 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q489
     have q491 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q484 _ q490
     have q492 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q485 q491
     have q493 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q494 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q493 2
     have q500 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
     have q501 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q500
     have q507 := fun (q495 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q496 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q498 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q495 :);
       have q499 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q496 :); have q505 := (fun (q497 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
       have q502 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q501 q497 :); have q503 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q499 q502 :); have q504 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q498 q503 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q504 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q505 :)
     have q508 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q507 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q509 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q494 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q508
     have q510 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q479 q492 q509
     have q516 := fun (q1 : ¬q2 / q3 ≤ q4) => have q217 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q216 q1 :); have q218 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q217 :);
       have q219 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q211 q218 :); have q220 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q219 :); have q221 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q220 :);
       have q222 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q179 q193 q221 :); have q223 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q171 q222 :); have q224 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q148 q223 :);
       have q225 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q124 q224 :); have q226 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q109 q225 :); have q251 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q250 q219 :);
       have q252 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q251 :); have q253 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q252 :); have q254 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q192 q242 q253 :);
       have q284 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q281 q251 q283 :); have q285 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q273 q284 :); have q286 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q285 :);
       have q287 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q267 q272 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q286) :); have q288 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q254 q287 :);
       have q334 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q322 q325 q284 q333 :); have q335 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q334 :); have q336 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q297 q303
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q335) :); have q371 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q336 q370 :); have q372 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q288 q371 :);
       have q409 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q285 :); have q418 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q409 q417 :); have q419 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q379 q42 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q43 _ q341 q42 q85)) q408 q418 :); have q420 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q406 q419 :);
       have q421 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q389 q420 :); have q442 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q425 _ _ _ q426 q334 q441 :);
       have q443 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ _ q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 _ q341 q43 q37 q301)) q424 q442 :);
       have q454 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 90 q285 :); have q455 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q28) q454 :);
       have q470 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q469 q210 q218 :); have q471 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q452 _ _ _ q453 q455 q470 :);
       have q472 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q445 q451 q471 :); have q511 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q472 q510 :); have q512 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q443 q511 :);
       have q513 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q421 q512 :); have q514 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q372 q513 :); have q515 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q226 q514 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q515 :)
     have q519 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q210
     have q521 := fun (q517 : (¬q4 ≤ 1 / q2 ^ 90 :)) => have q518 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le q4 _ q4 q32
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q208) q517) :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q518 q519 :)
     exact And.intro (Classical.byContradiction q516) (Classical.byContradiction q521))

lemma defect_pos (l : ℕ) : 0 < A.defect l := by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 : ℝ := Nat.cast (T A l)
                                                 let q4 := A.u.base
                                                 let q5 := Real.log (Nat.cast (Param.r q4))
                                                 let q6 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q5
                                                 let q7 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q6
                                                 let q8 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q5
                                                 let q10 : ℝ := Nat.cast q4.t
                                                 let q11 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q10)
                                                 let q12 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q10
                                                 let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q11
                                                 let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q12 + q16
                                                 let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q5 + q7 + q17
                                                 let q19 := q8 + q7 + q17
                                                 have q20 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q18 q19 q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q8 q7 q5
                                                   (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q5)))
                                                 let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q5 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q6
                                                 have q22 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q18 (q21 + q17) q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q17 q6 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q7 _ _ q6
                                                   (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)))
                                                 have q24 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q12
                                                 have q25 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q24
                                                 have q26 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q21 _ q25
                                                 have q27 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q11
                                                 have q28 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q12) _ q27
                                                 have q29 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q21 _ q28
                                                 have q33 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q8 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)
                                                 have q34 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q33
                                                 have q41 := fun (q3 : q7 = q8) (q9 : q11 = q12) (q13 : q11 ≤ q5) (q14 : 0 < q12) => have q23 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q20 q22
                                                   (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q3) :); have q30 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q26 q29 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q9) :);
                                                   have q31 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q23 q30 :); have q32 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q29
                                                   (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q21 _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q8 _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q5))) q13 :);
                                                   have q39 := (fun (q15 : q6 ≤ 0) => have q35 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q34 (OAI.NumberTheory.HeckeWeil.Money.payZero 1 q19) q15 :);
                                                   have q36 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q12 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
                                                   (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q17 _ q12 q25) q14) q35 :); have q37 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q32 q36 :);
                                                   have q38 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q31 q37 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q38 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q39 :)
                                                 have q42 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q5
                                                 have q43 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q10 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                 have q44 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                                 have q45 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q43 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q44)
                                                 have q46 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q10 q44
                                                 have q47 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r q4))
                                                 have q48 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q4.t
                                                 have q49 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q48 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                                   (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q10 q10 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q10)))
                                                 have q50 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q47 q49
                                                 have q51 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q50 (Param.r_eq q4)
                                                 have q52 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q46 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q51)
                                                 have q62 := fun (q53 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                   (q54 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                                   have q56 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                   (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                   (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q53 :); have q57 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                   (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                                   (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q54 :);
                                                   have q60 := (fun (q55 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q58 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q57
                                                   (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _))
                                                   (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q55) :); have q59 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q56 q58 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q59 :) :);
                                                   (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q60 :)
                                                 have q63 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q62 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                 have q64 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                                 have q65 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                                 have q66 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                 have q67 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                                 have q68 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q67 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                   (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                                   (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                   (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                 have q69 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q65 q68
                                                 have q70 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q69 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                                 have q71 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q64 q70
                                                 have q72 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q71
                                                 have q73 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q10
                                                 have q74 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q72 q73
                                                 have q75 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q74 (Param.t_big q4)
                                                 have q76 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q75
                                                 have q77 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q63 q76
                                                 have q78 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q41 q42 q45 q52 q77
                                                 have q79 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q78
                                                 have q80 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.L A.u) 100
                                                 have q81 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
                                                 have q82 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q6
                                                   (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
                                                   (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q5 _)) q81
                                                 have q83 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q6 99
                                                 have q84 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q82 q83
                                                 let q85 := q5 * 100
                                                 have q86 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q85 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q80 q84
                                                 have q87 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q86 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                                                 have q88 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q87 (@T_bounds X A l)
                                                 have q89 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q79 q88
                                                 have q90 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q2) q89
                                                 have q93 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q5
                                                 have q98 := fun (q91 : 0 < q6) => have q96 := (fun (q92 : q5 ≤ 0) => have q94 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q93 q92 :);
                                                   (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q94 q91 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q96 :)
                                                 have q99 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q98 q78
                                                 have q100 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q90 q99
                                                 have q101 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (@OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 _) q100
                                                 have q102 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (ParamV.L A.u) q2
                                                 have q103 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (q2⁻¹)
                                                 have q104 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr q85 _ q6
                                                   (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) q81) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q5 _)) q103
                                                 have q105 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q104 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ q5 _)
                                                   (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q5 _)))
                                                 have q106 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (q85 * q2⁻¹) _ q102 q105
                                                 have q107 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (defect A l)
                                                 have q108 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q106 q107
                                                 have q109 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q108 (@And.left _ _ (@defect_bounds X A l))
                                                 have q110 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q101 q109
                                                 have q112 := fun (q1 : ¬0 < defect A l) => OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q110 (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1)
                                                 exact Classical.byContradiction q112)

lemma tendsto_t (l : ℕ) : Tendsto (A.t l) atTop atTop :=
  tendsto_nat_floor_atTop.comp <| (tendsto_natCast_atTop_atTop.atTop_mul_const
    (A.rate_pos l)).atTop_div_const (Nat.cast_pos.mpr <| A.T_pos l)

lemma t_all (l j : ℕ) :
    j * A.rate l / A.T l ≤ (A.t l j : ℝ) + 1 ∧
    (A.t l j : ℝ) ≤ j * A.rate l / A.T l := by
  unfold t
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (T A l)
   let q3 := Nat.cast j * rate A l / q2
   let q4 : ℝ := Nat.cast ⌊q3⌋₊
   let q5 := q2⁻¹ * (rate A l * Nat.cast j)
   let q6 : ℝ := Int.cast ⌊q5⌋
   let q7 := max q6 0
   let q8 := q7 + 1
   let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q8
   have q10 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q9 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q7)
   let q11 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q6
   have q12 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q11 _ q10
   let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q5
   let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q13
   have q15 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q14 _ q12
   have q16 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q14 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q13 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _)))
   let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q8
   let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q7
   have q19 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q9 q17 q18 q8 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q8)
   have q20 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q11 _ q19
   have q21 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q14 _ q20
   have q22 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)
   have q23 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q16 q21 q22
   have q24 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos
   have q25 := OAI.NumberTheory.HeckeWeil.Money.DB.addNN _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.maxB q6 0) q24
   have q26 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast j * rate A l) q2
   have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q26 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ _))
   have q28 := OAI.NumberTheory.HeckeWeil.Money.Translate.nfloor q3
   have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ q27
   have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ max (Int.cast ⌊q3⌋) q6 0 0 q29 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0)
   have q31 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q28 q30
   have q32 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q31 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1)
   have q33 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q27 q32
   let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q6
   have q40 := OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q39 q11 (q18 + q17) q6 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q6)
   have q41 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q14 _ q40
   have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q7)
   have q43 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q39 _ q42
   have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q14 _ q43
   let q47 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q7
   have q48 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q47 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q8)
   have q49 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q39 _ q48
   have q50 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q14 _ q49
   have q51 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q13 (OAI.NumberTheory.HeckeWeil.Money.scale 2 q5) (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) q5 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)
   let q52 := q47 + q9
   have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q39 + q52) _ q51
   have q55 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q52 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q6)
   have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 (q39 + q52) (q11 + q52) q14 q6 q55
   have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q13 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 1)
   have q58 := OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q14 (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q13) (q11 + q52) 1 q57
   have q59 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q56 q58
   have q60 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q53 q59 (OAI.NumberTheory.HeckeWeil.Money.DB.floorB q5)
   have q63 := fun (q1 : ¬q3 ≤ q4 + 1) => have q34 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q33 q1 :); have q35 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q34 :);
     have q36 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q25 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q35) :); have q37 := (OAI.NumberTheory.HeckeWeil.Money.DB.floorNN _ q36 :);
     have q38 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.maxL _ _ q37) :); have q45 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q41 q44 q38 :);
     have q46 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q23 q45 :); have q54 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q50 q53 q35 :); have q61 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q54 q60 :);
     have q62 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q46 q61 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q62 :)
   have q65 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
   have q66 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q2) q65
   have q67 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ (@And.left _ _ (@rate_bounds X A l))
   have q68 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast j)
   have q69 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q68
   have q70 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q67 q69
   have q71 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q66 q70
   have q72 := OAI.NumberTheory.HeckeWeil.Money.DB.floorNN _ q71
   have q73 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.maxL _ _ q72)
   have q74 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q11 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q7)
   have q75 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 (q11 + q18) (q11 + q47) q13 q7 q74
   have q76 := OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q11 (OAI.NumberTheory.HeckeWeil.Money.scale 2 q6) q18 q6 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)
   have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q13 _ q76
   have q78 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q75 q77 q73
   have q83 := fun (q64 : ¬q4 ≤ q3) => have q79 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le q4 q3 q7 q5 q31 q27) q64) :);
     have q80 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q13 _ _ q5 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)) q75 q79 :);
     have q81 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q6 q5 q77 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q13 _ _ q5 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5))
     (@OAI.NumberTheory.HeckeWeil.Money.DB.floorA q5)) q80 :); have q82 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q78 q81 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q82 :)
   exact And.intro (Classical.byContradiction q63) (Classical.byContradiction q83))

lemma t_bounds (l : ℕ) : ∀ᶠ j in atTop,
    j * A.rate l / (2 * A.T l) ≤ A.t l j ∧
    (A.t l j : ℝ) ≤ j * A.rate l / A.T l := by
  filter_upwards [(A.tendsto_t l).eventually (eventually_ge_atTop 10)] with j hj
  exact ⟨by (set_option backward.isDefEq.respectTransparency false in
             let q2 := Nat.cast j * rate A l
             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
             let q4 : ℝ := Nat.cast (T A l)
             let q5 : ℝ := Nat.cast (t A l j)
             let q6 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q4
             let q7 := q6⁻¹
             let q8 := Real.log q7
             let q9 := Real.log q4
             let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q9
             have q11 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q8)
             let q12 := Real.log q6
             let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q12
             let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q13
             have q15 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q14 _ q11
             let q16 := rate A l * Nat.cast j
             let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q16)
             let q18 := q7 * q16
             let q19 := Real.log q18
             let q20 := q17 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q19
             let q21 := Real.log q4⁻¹
             let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q21
             let q23 := q4⁻¹ * q16
             let q24 := Real.log q23
             let q25 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q24
             let q26 := q22 + q25
             let q27 := q20 + q26
             have q28 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _ q15
             let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q12
             have q30 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q29 q13 (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q12 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q12)
             let q31 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q8
             let q32 := q10 + q31
             have q33 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q32 _ q30
             have q34 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _ q33
             have q35 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q34
             have q36 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q28 q35 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q8 _ (@Real.log_inv q6))
             have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q31 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9)
             let q38 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q9 + q31
             let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q29
             have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q32 q38 q39 q9 q37
             have q41 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _ q40
             have q42 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q41
             have q43 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q21)
             have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ q43
             let q45 := q39 + q38
             have q46 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q45 _ q44
             have q47 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (Real.log_inv q4)
             have q48 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q42 q46 q47
             have q49 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q17 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q19)
             let q50 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q21 + q25
             have q51 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q50 _ q49
             have q52 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q45 _ q51
             have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log q16)
             let q54 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q19
             have q55 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q54 _ q53
             have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q50 _ q55
             let q57 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q8
             let q58 := q39 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q9 + q57)
             have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _ q56
             have q60 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q45 _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q38 _ q39 q8
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q31 _ _ q8 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q8)))) q59
             have q61 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)
             have q62 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv q2 (2 * q4)
             have q63 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast j) (rate A l)
             have q64 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
             have q65 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q64 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4)
             have q66 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q65
             have q67 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q63 q66
             have q68 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q16 q7
             have q69 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q67 q68
             have q70 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q62 q69
             have q71 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q70 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)
             have q80 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q22 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q24)
             let q81 := q17 + q54
             have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q81 _ q80
             have q83 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _ q82
             have q84 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 9 0
             have q85 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
             have q86 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q85 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)
             have q87 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q86 hj
             have q88 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q84 q87
             have q89 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv q2 q4
             have q90 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q89 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q23 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q2 q16 _ _ q63
               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q16 _))
             have q91 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) q90
             have q92 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q91 (@And.right _ _ (@t_all X A l j))
             have q93 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q88 q92
             have q94 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q93
             have q95 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payPlus 1 _ _ _ q21 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q58 q21
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q26 q50 _ q21 q43)) q59) q83 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q94)
             have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
             have q97 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q96
             let q98 := q10 + q57
             have q99 := OAI.NumberTheory.HeckeWeil.Money.payLeft 1 (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q29) q39 q98 (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q97
             let q100 := q81 + (q22 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q24)
             have q101 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q100 _ q99
             have q102 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q101 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q58 q100 q9 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q98 _ q39 q9
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q10 _ q57 q9 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9))))
             have q109 := fun (q103 : 0 < q7) => have q107 := (fun (q104 : q6 ≤ 0) => have q105 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q6) q104 :);
               (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q105 q103 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q107 :)
             have q117 := fun (q110 : 0 < q18) (q111 : 0 ≤ q16) => have q115 := (fun (q112 : q7 ≤ 0) => have q113 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q112 q111 :);
               (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q113 q110 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q115 :)
             have q118 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ (@And.left _ _ (@rate_bounds X A l))
             have q119 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast j)
             have q120 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q119
             have q121 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q118 q120
             let q126 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q13 + q98
             let q127 := q81 + q26
             let q128 := q14 + q98
             have q129 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 (q126 + q127) (q128 + q127) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q14 q98 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q13 _ q96)))
             have q130 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q26 _ q49
             have q131 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q128 _ q130
             have q132 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q129 q131
             have q133 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q23
             let q136 := q5 + 1
             let q143 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q18
             let q144 := q143 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q5
             let q145 := OAI.NumberTheory.HeckeWeil.Money.scale 62379 1 + q144
             let q146 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q23
             let q147 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) + q146
             let q148 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q136
             let q149 := q148 + OAI.NumberTheory.HeckeWeil.Money.scale 90000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
             let q150 := q147 + q149
             let q151 := q145 + q150
             let q152 := OAI.NumberTheory.HeckeWeil.Money.scale 62389 1 + q144
             have q153 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10 q151 (q152 + q150) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10 _ _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 62379 10 _)))
             have q154 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q145 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q147 _ q149 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q146 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
             let q155 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) + q146
             have q156 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q151 (q145 + (q155 + q149)) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) q154
             have q158 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q145 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q149 q155 q136 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q148 _ q136
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q136)))
             have q159 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q143 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q5)
             have q160 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 62379 1) _ q159
             let q161 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q136 + OAI.NumberTheory.HeckeWeil.Money.scale 90000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
             let q162 := q155 + q161
             have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q162 _ q160
             have q164 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q163 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q162 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 62379 1 _)))
             have q168 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q143 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 2 q5)
             have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 62380 1) _ q168
             have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q162 _ q169
             have q171 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q5) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q18)
             have q172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 62380 1) _ q171
             have q173 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q162 _ q172
             have q175 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)
             have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q146 _ q175
             have q177 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q161 _ q176
             let q178 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q18
             have q179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 62380 1 + (q178 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q5)) _ q177
             have q180 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q178 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)
             have q181 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 62380 1) _ q180
             have q182 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q147 + q161) _ q181
             let q186 := q178 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q5
             let q187 := OAI.NumberTheory.HeckeWeil.Money.scale 62380 1 + q186
             have q188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q187 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q147 q161 q23 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q146 _ q23
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q23)))
             have q189 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q136
             have q190 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 90000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q189
             let q191 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q23
             have q192 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q191 _ q190
             have q193 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q187 _ q192
             let q195 := OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q186
             let q196 := q191 + q149
             let q197 := q195 + q196
             have q198 := OAI.NumberTheory.HeckeWeil.Money.payScale 9 6931 q197 (q187 + q196) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 62379 _ q187 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 62379 _ _ q186 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 62379 _)))
             have q199 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q195 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 90000 q149 _ q191 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 90000 _ _ q148 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 90000 90000 _)))
             have q200 := OAI.NumberTheory.HeckeWeil.Money.payScale 9 10000 q197 (q195 + (q191 + (q148 + OAI.NumberTheory.HeckeWeil.Money.scale 180000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q199
             let q203 := OAI.NumberTheory.HeckeWeil.Money.scale 62389 1 + q186 + q196
             have q204 := OAI.NumberTheory.HeckeWeil.Money.payScale 9 6932 q197 q203 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 62388 q195 _ q196 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 62388 _ _ q186 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 62388 _)))
             have q206 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q152 + q196) q203 q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q152 _ q196 q18 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q144 q186 _ q18
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q143 q178 _ q18 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q18))))
             have q207 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q23)
             have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q149 _ q207
             have q209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q152 _ q208
             have q216 := fun (q134 : OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10 1) (q135 : q136 = q136) (q137 : q5 < q18)
               (q138 : OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0 ≤ q5) (q139 : q23 ≤ q136) (q140 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q141 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
               have q157 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q153 q156 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q134) :); have q165 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q135 :);
               have q166 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q158 q164 q165 :); have q167 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q157 q166 :);
               have q174 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q170 q173 q137 :); have q183 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q179 q182 q138 :);
               have q184 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q174 q183 :); have q185 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q167 q184 :);
               have q194 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q188 q193 q139 :); have q201 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q198 q200 q140 :);
               have q202 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q194 q201 :); have q205 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q200 q204 q141 :); have q214 := (fun (q142 : q143 ≤ q23) =>
               have q210 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q206 q209 q142 :); have q211 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q205 q210 :);
               have q212 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q202 q211 :); have q213 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q185 q212 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q213 :) :);
               (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q214 :)
             have q217 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q136
             have q224 := fun (q1 : ¬q2 / (2 * q4) ≤ q5) => have q72 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q71 q1 :); have q73 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q72 :);
               have q74 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q61 q73 :); have q75 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q74 :); have q76 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q75 :);
               have q77 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q52 q60 q76 :); have q78 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q48 q77 :); have q79 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q36 q78 :);
               have q122 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q117 q74 q121 :); have q123 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q109 q122 :); have q124 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q123 :);
               have q125 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q102 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q100 q12 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q98 q12
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q29 q13 _ q12 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q12)))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q124) :);
               have q218 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q216 (OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9 0) q217 q73 q87 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _
               (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q136 q23 q136 q90 q217) (@And.left _ _ (@t_all X A l j))) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper :);
               have q219 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q133 _ q143 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q18 q19 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q18) 1) q93 q218 :);
               have q220 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q100 _ q24 q82) q132 q219 :); have q221 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q125 q220 :);
               have q222 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q95 q221 :); have q223 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q79 q222 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q223 :)
             exact Classical.byContradiction q224), (A.t_all l j).2⟩

lemma H_le (l j : ℕ) : A.H l j ≤ A.J l j :=
  Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by decide) _)

lemma J_le (l j : ℕ) : (A.J l j : ℝ) ≤ j * A.rate l := by
  unfold J
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (-1)
   let q3 : ℝ := Nat.cast (T A l)
   let q4 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q3
   have q5 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q4 _ q2
   have q6 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ q5
   let q7 := q3 + -1
   let q8 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q7
   let q9 := max q7 0
   let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q9
   let q11 := q10 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q12 := q8 + q11
   have q13 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q12 _ q6
   have q14 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6931 1 1
   have q15 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q4 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (-1)) _ q14
   have q16 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q12 _ q15
   have q17 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q16
   have q18 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (-1)
   have q19 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q18
   have q20 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q13 q17 q19
   have q21 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (-1)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)
   have q22 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q21
   let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q7
   let q24 := q23 + q11
   have q25 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ q22
   have q26 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q24 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ q2)))
   have q27 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7)
   have q28 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q12 _ q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q8 q11 q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q7))) q26 q27
   let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (-1)
   let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q29
   let q31 := q30 + q24
   have q32 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q31 (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q29 + q24) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q24 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
   have q33 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q30 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q11 _ q23 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q10 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
   have q34 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q31 (q30 + (q23 + (q10 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (Real.log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q33
   have q35 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q32 q34 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
   have q36 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q28 q35
   have q37 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q20 q36
   have q38 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q31 (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q29 + q24) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q30 _ q24 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q29 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6932 _)))
   have q39 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q34 q38 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + (q4 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (-1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q11 _ q23 q9
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q10 _ _ q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9)))
   let q42 := Real.log q3
   let q43 := Real.log q9
   have q49 := fun (q41 : q42 < q43) (q44 : 0 < q9) => have q47 := (fun (q45 : q9 ≤ q3) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q9 q43
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q9) _ q3 q42 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) q44 q45) q41 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q47 :)
   let q51 := rate A l * Nat.cast j
   let q52 := Real.log q51
   let q53 : ℝ := Nat.cast (t A l j)
   let q54 := q53 * q9
   let q55 := Real.log q54
   let q57 := q3⁻¹
   let q58 := q57 * q51
   let q59 := Real.log q58
   let q60 := Real.log q57
   let q62 := Real.log q53
   let q66 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q52
   have q67 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q60)
   let q68 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q59
   let q69 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q42 + q68
   have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q69 _ q67
   let q71 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q55
   let q72 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q62
   let q73 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q43
   let q74 := q72 + q73
   let q75 := q71 + q74
   have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q75 _ q70
   have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q42)
   let q78 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q42
   let q79 := q78 + q68
   let q80 := q66 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q60
   have q81 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q79 q69 q80 q42 q77
   have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q75 _ q81
   have q83 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q82
   have q86 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q73 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q62)
   let q87 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q62
   let q88 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q55
   have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q74 (q87 + q73) q88 q62 q86
   let q90 := q80 + q79
   have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q90 _ q89
   have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q87 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q43)
   have q93 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q88 _ q92
   have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q90 _ q93
   have q95 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q91 q94
   have q97 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q78 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q59)
   have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q80 _ q97
   let q99 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q43
   let q100 := q88 + (q87 + q99)
   have q101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ q98
   let q102 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q60
   have q103 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q52)
   let q104 := q78 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q59
   have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q103
   have q106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ q105
   have q107 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q100 q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q80 _ _ q60 q67)) q106
   let q111 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q52 + q102
   let q112 := q111 + q104
   have q113 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q112 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q88 q62 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q72 q87 q99 q62
     (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q62)))
   have q114 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ q97
   let q115 := q72 + q99
   let q116 := q88 + q115
   have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q112 (q111 + q79) q116 q59 q114
   have q120 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q72 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q43)
   have q121 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q74 q115 q71 q43 q120
   let q122 := q66 + q102
   have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q75 (q71 + q115) (q122 + q79) q43 q121
   have q124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q122 _ q77
   have q125 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 (q122 + q79) (q122 + q69) q75 q42 q124
   have q132 := fun (q50 : q52 < q55) (q56 : q59 = q60 + q52) (q61 : q62 ≤ q59) (q63 : q55 = q62 + q43) (q64 : q60 = -q42) => have q84 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q64 :);
     have q85 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q76 q83 q84 :); have q96 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q75 _ q55
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q71 q74 q55 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q55))) q95 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q55 _ q63) :);
     have q108 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q101 q107 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q59 _ q56) :); have q109 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q96 q108 :);
     have q110 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q85 q109 :); have q118 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q113 q117 q61 :); have q119 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q116 q52 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q111 q79 q52 q103)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q116 _ _ q55
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q88 q71 q115 q55 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q55))) q50 :); have q130 := (fun (q65 : q43 ≤ q42) =>
     have q126 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q123 q125 q65 :); have q127 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q119 q126 :); have q128 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q118 q127 :);
     have q129 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q110 q128 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q129 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q130 :)
   have q140 := fun (q133 : 0 < q58) (q134 : 0 ≤ q57) => have q138 := (fun (q135 : q51 ≤ 0) => have q136 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q134 q135 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q136 q133 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q138 :)
   have q148 := fun (q141 : 0 < q54) (q142 : 0 ≤ q9) => have q146 := (fun (q143 : q53 ≤ 0) => have q144 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q143 q142 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q144 q141 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q146 :)
   have q149 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ (@And.left _ _ (@rate_bounds X A l))
   have q150 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast j)
   have q151 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q150
   have q152 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q149 q151
   have q153 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul (T A l - 1) (t A l j)
   have q154 := OAI.NumberTheory.HeckeWeil.Money.Translate.nsub (T A l) 1
   have q155 := OAI.NumberTheory.HeckeWeil.Money.Translate.rsub q3 (Nat.cast 1)
   have q156 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have q157 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ 1 q156
   have q158 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q157
   have q159 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q155 q158
   have q160 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q159 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0)
   have q161 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q154 q160
   have q162 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q53
   have q163 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q161 q162
   have q164 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q9 q53
   have q165 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q163 q164
   have q166 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q153 q165
   have q167 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast j) (rate A l)
   have q168 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q166 q167
   have q173 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast j * rate A l) q3
   have q174 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q173 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q58 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ q51 q57 q57 q167
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q57)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q51 q57))
   have q175 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q162 q174
   have q176 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q175 (@And.right _ _ (@t_all X A l j))
   have q178 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
   have q179 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q3) q178
   have q193 := fun (q186 : 0 < q54) (q187 : 0 ≤ q53) => have q191 := (fun (q188 : q9 ≤ 0) => have q189 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q187 q188 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q189 q186 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q191 :)
   have q194 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q162
   have q202 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q4 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 1)
   let q203 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (-1) + q8
   have q204 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q203 _ q202
   have q205 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q204
   have q207 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q3)
   have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q203 _ q207
   have q209 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (-1)
   have q210 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q8 _ q209
   have q211 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q203 (OAI.NumberTheory.HeckeWeil.Money.scale 2 (-1) + q8) (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + q4) (-1) q210
   have q212 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q208 q211
   have q215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (-1)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q7)
   let q216 := OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q4
   have q217 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ q215
   have q218 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q216 + q203)
   have q224 := fun (q198 : @Eq ℝ (-1) (-1)) (q199 : q7 = q7) (q200 : 1 ≤ q3) => have q206 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q205 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q203 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q8 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q198) :); have q213 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q212
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q203 _ _ q7 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q8 _ _ q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q7))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q199) :);
     have q214 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q206 q213 :); have q222 := (fun (q201 : q7 < 0) => have q219 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q217 q218 q201 :);
     have q220 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 1))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q4 _ q3 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q3))) q200) q219 :);
     have q221 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q214 q220 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q221 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q222 :)
   have q225 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
   have q232 := fun (q226 : 0 < q57) => have q230 := (fun (q227 : q3 ≤ 0) => have q228 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q3) q227 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q228 q226 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q230 :)
   have q240 := fun (q233 : 0 < q58) (q234 : 0 ≤ q51) => have q238 := (fun (q235 : q57 ≤ 0) => have q236 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q235 q234 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q236 q233 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q238 :)
   have q251 := fun (q1 : ¬Nat.cast ((T A l - 1) * t A l j) ≤ Nat.cast j * rate A l) => have q169 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q168 q1 :); have q170 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q169 :);
     have q171 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q152 q170 :); have q172 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q148 q171 (OAI.NumberTheory.HeckeWeil.Money.DB.maxB q7 0) :);
     have q177 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q172 q176 :); have q180 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q140 q177 q179 :); have q181 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q180 q170 :);
     have q182 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q177 :); have q183 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q172 q176 :); have q184 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q171 :);
     have q185 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q132 q181 q182 q183 q184 (Real.log_inv q3) :); have q195 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q193 q171 q194 :);
     have q196 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q49 q185 q195 :); have q197 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q24 q3
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q29 _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q4 _ _ q3 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)))) q40 q196 :);
     have q241 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q240 q177 q152 :); have q242 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q232 q241 :); have q243 := (OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q225 q242 :);
     have q244 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q224 q18 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) q243 :); have q245 := (OAI.NumberTheory.HeckeWeil.Money.DB.maxL _ _ q244 :);
     have q246 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q245 :); have q247 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q40 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q24 q12 _ q7
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q23 q8 q11 q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q7))) q246 :); have q248 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q197 q247 :);
     have q249 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q39 q248 :); have q250 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q37 q249 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q250 :)
   exact Classical.byContradiction q251)

lemma dF_lt : A.u.dF < A.u.D := by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := A.u.base
                                    let q3 : ℝ := Nat.cast (Param.r q2)
                                    let q4 := q3 ^ 5
                                    have q5 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (Real.log q4)
                                    let q6 : ℝ := Nat.cast q2.t
                                    let q7 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q6)
                                    let q8 := OAI.NumberTheory.HeckeWeil.Money.scale 19999999995 q7
                                    have q9 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q8 _ q5
                                    let q10 := ParamV.P A.u
                                    let q11 := q10 ^ 200000000
                                    let q12 := Real.log q11
                                    let q13 := Real.log (q3 ^ 100)
                                    let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q13
                                    let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q12 + q14
                                    have q16 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q9
                                    let q17 := Real.log q10
                                    let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q17
                                    let q19 := Real.log q3
                                    let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 20000000000 q19
                                    let q21 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q6
                                    let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 19999999995 q21
                                    let q23 := q18 + (q20 + q22)
                                    have q24 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q16
                                    have q25 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5 q20 _ q22 q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20000000000 5 q19))
                                    let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q4)
                                    let q27 := q26 + q8
                                    let q28 := q27 + q15
                                    have q29 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q28 _ q25
                                    let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 20000000005 q19 + q22
                                    let q31 := q18 + q30 + q28
                                    have q32 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 5 (q23 + q28) q31 q19 q29
                                    have q33 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q24 q32 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q3 5))
                                    let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q17
                                    let q35 := q34 + q30
                                    have q36 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 200000000 (q35 + q28) q31 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200000000 _ _ q28 q17
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200000000 _ q18 q30 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 200000000 q17)))
                                    have q37 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q15 _ q27 q12 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q14 q12
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q12)))
                                    have q38 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q10 200000000
                                    have q39 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q36 q37 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q38)
                                    have q40 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q33 q39
                                    let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q12
                                    let q42 := q27 + (q41 + q14)
                                    have q43 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q42 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20000000000 _ q30 q34 q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20000000000 _ _ q22 q19
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5 20000000000 q19)))
                                    let q44 := OAI.NumberTheory.HeckeWeil.Money.scale 5 q19
                                    let q45 := q34 + (q44 + q22)
                                    have q46 := OAI.NumberTheory.HeckeWeil.Money.payScale 200000000 100 (q45 + q42) (q35 + q42) q19 q43
                                    have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 200000000 200000000 q13
                                    let q48 := OAI.NumberTheory.HeckeWeil.Money.scale 400000000 q13
                                    have q49 := OAI.NumberTheory.HeckeWeil.Money.payRight 200000000 q14 q48 q41 q13 q47
                                    have q50 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q27 _ q49
                                    have q51 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q45 _ q50
                                    have q52 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q46 q51 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q13 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q3 100))
                                    have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 19999999995 q21
                                    have q54 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q53
                                    have q55 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ q54
                                    let q56 := q41 + q48
                                    let q57 := q27 + q56
                                    have q58 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q57 _ q55
                                    have q59 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 19999999995 19999999995 q7
                                    have q60 := OAI.NumberTheory.HeckeWeil.Money.payRight 19999999995 q8 (OAI.NumberTheory.HeckeWeil.Money.scale 39999999990 q7) q26 q7 q59
                                    have q61 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q56 _ q60
                                    let q62 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q21
                                    have q63 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q34 + (q44 + q62)) _ q61
                                    have q64 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q6 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                    have q65 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                    have q66 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q64 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q65)
                                    have q67 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q58 q63 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q66)
                                    have q68 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q52 q67
                                    have q69 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q40 q68
                                    have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q57 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19999999995 _ _ q34 q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 19999999995 q44 q20 q62 q19
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5 19999999995 q19)))
                                    have q71 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q6 q65
                                    have q72 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q2.t
                                    have q73 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q72 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                      (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q6 q6 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q6)))
                                    have q74 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q73
                                    have q75 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q74 (Param.r_eq q2)
                                    have q76 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q71 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q75)
                                    have q77 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q63 q70 q76
                                    have q78 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ q3 q71 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q75))
                                    have q79 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X A.u) 100
                                    have q80 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q79 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
                                      (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q3 99))
                                    have q81 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q10
                                    have q82 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q80 q81
                                    have q83 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q82 (@And.left _ _ (@ParamV.P_bounds _))
                                    have q84 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q78 q83
                                    let q85 := q20 + q62
                                    let q86 := q34 + q85
                                    have q87 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q86 _ q50
                                    have q88 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 200000000 q17
                                    have q89 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q85 _ q88
                                    have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeft 200000000 q86 (q18 + q85) q42 q17 q89
                                    have q91 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q87 q90 q84
                                    have q92 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q77 q91
                                    have q102 := fun (q93 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                      (q94 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                      have q96 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q93 :); have q97 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q94 :); have q100 := (fun (q95 : Real.log
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q98 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q97 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q95) :);
                                      have q99 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q96 q98 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q99 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q100 :)
                                    have q103 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q102 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                    have q104 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                    have q105 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                    have q106 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                    have q107 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                    have q108 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q107 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                      (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                    have q109 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q105 q108
                                    have q110 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q109 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                    have q111 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q104 q110
                                    have q112 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q111
                                    have q113 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q112 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q6)
                                    have q114 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q113 (Param.t_big q2)
                                    have q115 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q114
                                    have q116 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q103 q115
                                    have q117 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 19999999995 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 19999999995 _ q23 q42 q21
                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 19999999995 q85 _ q18 q21 (@OAI.NumberTheory.HeckeWeil.Money.payRight 19999999995 q62 q22 q20 q21 q53))) q116
                                    have q118 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q15 _ q27 q12 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q41 q14 q12
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q12)))
                                    have q119 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q11
                                    have q120 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q78 q83
                                    have q121 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 200000000 q120
                                    let q123 : ℝ := Nat.cast (ParamV.D A.u)
                                    have q126 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q123) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q11)
                                    have q127 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ q126
                                    have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q123
                                    have q129 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q11) _ q128
                                    have q130 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ q129
                                    have q136 := fun (q122 : q123 = q11) (q124 : q123 ≤ q4) => have q131 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q127 q130 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q122) :);
                                      have q134 := (fun (q125 : q4 < q11) => have q132 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q4 q11
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q4)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q11
                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q11 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q11))) q125) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q123 q4
                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q123 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q123 q128)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q4
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q4)) q124) :); have q133 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q131 q132 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q133 :) :);
                                      (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q134 :)
                                    have q137 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q123
                                    have q138 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q10 Param.B
                                    have q139 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q10 (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q138 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q11
                                      (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q10 q10 _ _ q81 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199999999)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q10 199999999))
                                    have q140 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q137 q139
                                    have q141 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q140 (ParamV.D_real A.u)
                                    have q142 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow (ParamV.r A.u) 5
                                    have q143 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (Nat.cast (ParamV.r A.u)) 5
                                    have q144 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q143 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 4)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q3 4))
                                    have q145 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q142 q144
                                    have q146 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_lt (ParamV.dF A.u) _ _ _ q145 q137
                                    have q155 := fun (q1 : ¬ParamV.dF A.u < ParamV.D A.u) => have q147 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q146 q1 :); have q148 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q147 :);
                                      have q149 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q136 q141 q148 :); have q150 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q119 _ _ _
                                      (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) q121 q149 :); have q151 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q118 q24 q150 :);
                                      have q152 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q117 q151 :); have q153 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q92 q152 :);
                                      have q154 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q69 q153 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q154 :)
                                    exact Classical.byContradiction q155)

lemma H_ge (l : ℕ) : ∀ᶠ j in atTop,
    0.7 * (j * A.rate l) ≤ (A.H l j : ℝ) := by
  filter_upwards [(A.tendsto_t l).eventually (eventually_ge_atTop 10)] with j hj
  have haux (a b : ℕ) (x : ℝ) (ha : 100 ≤ a) (hb : 10 ≤ b)
      (h : x / a ≤ b + 1) : 0.7 * x ≤ ((a-2:ℕ) * b : ℕ) := by
    rw [div_le_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
                         have q3 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
                         have q4 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast a)
                         have q5 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q3 q4
                         have q6 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q5 ha
                         have q7 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q2 q6
                         have q9 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast a))) => OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q7 (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1)
                         exact Classical.byContradiction q9))] at h
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    have ha' : (100 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (10 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith only [h, ha', hb']
  exact haux _ _ _ (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 := A.u.base
                        let q3 := Real.log (Nat.cast (Param.r q2))
                        let q4 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q3
                        let q5 := Real.log q4
                        have q6 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1024000000 q5
                        have q7 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q6
                        let q8 := Real.log q3
                        let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 q8
                        let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 2037760000 (Real.log 1) + q9
                        have q11 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q7
                        have q12 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                          (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032492124040000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q11
                        let q13 := Real.log (q4 ^ 100)
                        let q14 : ℝ := Nat.cast (T A l)
                        let q15 := Real.log q14
                        let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 q13 + OAI.NumberTheory.HeckeWeil.Money.scale 10240000 q15
                        let q17 : ℝ := Nat.cast q2.t
                        let q18 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q17
                        let q19 := Real.log q18
                        let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 q19
                        let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q20
                        let q22 := Real.log q17
                        let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 q22
                        let q24 := q23 + OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log (Real.exp
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 2027520000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1013760000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
                        let q25 := q16 + q21 + q24
                        have q26 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q12
                        let q27 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q5
                        let q28 := q27 + OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                        let q29 := q10 + q28
                        let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032492124040000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q29
                        let q31 := OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 q5
                        let q32 := q31 + OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                        let q33 := q10 + q32
                        let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032492124040000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q33
                        have q35 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000 100 (q30 + q25) (q34 + q25) q5 q26
                        have q36 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 q16 _ q21 q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 _ _ _ q13
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10240000 10240000 q13)))
                        have q37 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q30 _ q36
                        have q38 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q35 q37 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q13 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q4 100))
                        have q39 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 10240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                        have q40 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032492124040000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q39
                        have q41 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q40
                        let q42 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q13
                        let q43 := q42 + OAI.NumberTheory.HeckeWeil.Money.scale 10240000 q15
                        let q44 := q43 + q21
                        let q45 := q44 + q24
                        have q46 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ q41
                        let q47 := OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032492124040000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q29
                        let q48 := q47 + q45
                        have q49 := OAI.NumberTheory.HeckeWeil.Money.payScale 1024000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q48 (q30 + q45) 1 q46
                        have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1024000000 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                        have q51 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032492124040000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q50
                        have q52 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                          (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1) _ q51
                        have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q52
                        have q54 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ q53
                        have q55 := OAI.NumberTheory.HeckeWeil.Money.payScale 1024000000 1 q48
                          (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 2048000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032492124040000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q29 + q45)
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q54
                        have q56 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q49 q55 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
                          (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                        have q57 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q38 q56
                        have q58 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1024000000 1024000000 (Real.log (Real.exp
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                        have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q58
                        have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2027520000 (Real.log
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1013760000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q59
                        have q61 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q60
                        have q62 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q47 _ q61
                        have q63 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q54 q62 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                        have q64 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                          (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032492124040000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2037760000 q10 _ q28 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2037760000 _ _ q9 _
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2037760000 2037760000 _)))
                        let q65 := q23 + OAI.NumberTheory.HeckeWeil.Money.scale 2048000000 (Real.log (Real.exp
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                        let q66 := q44 + (q65 + (OAI.NumberTheory.HeckeWeil.Money.scale 2027520000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1013760000 (Real.log
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
                        have q67 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q66 _ q64
                        have q68 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ Real.log_one
                        have q69 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 2037760000 _) q67 q68
                        have q70 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q63 q69
                        have q71 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q57 q70
                        have q72 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490096520000 2027520000 (Real.log
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                        have q73 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q72
                        have q74 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                          (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1) _ q73
                        let q75 := OAI.NumberTheory.HeckeWeil.Money.scale 3061760000 (Real.log 1) + q9
                        let q76 := q75 + q28
                        have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q76 _ q74
                        have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q66 _ q77
                        let q79 := OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490096520000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q76
                        let q80 := q79 + q66
                        have q81 := OAI.NumberTheory.HeckeWeil.Money.payScale 1013760000 2 q80
                          (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032492124040000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q76 + q66) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q78
                        have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                          (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032492124040000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1013760000 q75 _ q28 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1013760000 _ _ q9 _
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3061760000 1013760000 _)))
                        have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q66 _ q82
                        have q84 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q81 q83
                        have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1013760000 1013760000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
                        have q86 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2027520000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))) _ q85
                        have q87 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q65 _ q86
                        have q88 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q87
                        have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _ q88
                        have q90 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q84 q89 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                        have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2027520000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0))
                        have q92 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1013760000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q91
                        have q93 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q65 _ q92
                        have q94 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q93
                        have q95 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _ q94
                        let q96 := q44 + (q65 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1013760000 (Real.log
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
                        have q97 := OAI.NumberTheory.HeckeWeil.Money.payScale 1013760000 2 (q79 + q96) q80 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)) q95
                        have q98 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q97 q89
                        have q99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                          (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490096520000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1013760000 q28 _ q75 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1013760000 _ _ q27 _
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1024000000 1013760000 _)))
                        have q100 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q96 _ q99
                        have q101 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q98 q100 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 4 2 3 rfl))
                        have q102 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q90 q101
                        let q103 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q22 + OAI.NumberTheory.HeckeWeil.Money.scale 2048000000 (Real.log (Real.exp
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                        let q104 := q103 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1013760000 (Real.log
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
                        have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 _ q21 q43 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1024000000 _ _ q20 _
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1024000000 _)))
                        let q106 := q27 + OAI.NumberTheory.HeckeWeil.Money.scale 2037760000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                        let q107 := OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490096520000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q75 + q106)
                        have q108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ q105
                        have q109 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1024000000 q22
                        have q110 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2048000000 (Real.log (Real.exp
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q109
                        have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1013760000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q110
                        have q112 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q111
                        have q113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ q112
                        have q114 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q108 q113
                        have q115 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1024000000 1024000000 q19
                        have q116 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q115
                        have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ q116
                        have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q117
                        have q119 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ q118
                        have q129 := fun (q120 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                          (q121 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                          have q123 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q120 :); have q124 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q121 :); have q127 := (fun (q122 : Real.log
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q125 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q124 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q122) :);
                          have q126 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q123 q125 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q126 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q127 :)
                        have q130 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q129 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                        have q131 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                        have q132 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                        have q133 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                        have q134 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                        have q135 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q134 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                        have q136 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q132 q135
                        have q137 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q136 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                        have q138 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q131 q137
                        have q139 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q138
                        have q140 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q17
                        have q141 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q139 q140
                        have q142 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q141 (Param.t_big q2)
                        have q143 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q142
                        have q144 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q130 q143
                        have q145 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q144
                        have q146 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q114 q119 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q145)
                        have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1013760000 1024000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                        have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q27 _ q147
                        let q149 := OAI.NumberTheory.HeckeWeil.Money.scale 3061760000 (Real.log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q8
                        have q150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q149 _ q148
                        have q151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                          (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490096520000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q150
                        let q152 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 2048000000 q19
                        let q153 := q43 + q152
                        let q154 := q153 + q104
                        have q155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q154 _ q151
                        have q156 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1024000000 q8
                        have q157 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3061760000 (Real.log 1)) _ q156
                        have q158 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q106 _ q157
                        have q159 := OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 (q149 + q106) (q75 + q106)
                          (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490096520000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) q8 q158
                        have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q154 _ q159
                        have q161 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q155 q160
                        have q162 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1013760000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q6
                        have q163 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q149 _ q162
                        have q164 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                          (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490096520000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q163
                        have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q154 _ q164
                        let q167 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q4
                        let q168 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q3
                        let q170 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q17)
                        let q174 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q170
                        let q175 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q18 + q174
                        let q176 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q3 + q167 + q175
                        let q177 := q168 + q167 + q175
                        have q178 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q176 q177 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q168 q167 q3
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q3)))
                        let q179 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q4
                        have q180 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q176 (q179 + q175) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q175 q4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q167 _ _ q4
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)))
                        have q182 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q18
                        have q183 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q174 _ q182
                        have q184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q183
                        have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q170
                        let q186 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q18
                        have q187 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q186 _ q185
                        have q188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q187
                        have q192 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q168 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)
                        have q193 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q175 _ q192
                        have q200 := fun (q166 : q167 = q168) (q169 : q170 = q18) (q171 : q170 ≤ q3) (q172 : 0 < q18) => have q181 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q178 q180
                          (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q166) :); have q189 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q184 q188 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q169) :);
                          have q190 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q181 q189 :); have q191 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q188 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q179 _ _ q3
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q168 _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q3))) q171 :); have q198 := (fun (q173 : q4 ≤ 0) =>
                          have q194 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q193 (OAI.NumberTheory.HeckeWeil.Money.payZero 1 q177) q173 :); have q195 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _
                          (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q18 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q175 _ q18 q183) q172) q194 :);
                          have q196 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q191 q195 :); have q197 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q190 q196 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q197 :) :);
                          (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q198 :)
                        have q201 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q3
                        have q202 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q17 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                        have q203 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                        have q204 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q202 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q203)
                        have q205 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q17 q203
                        have q206 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r q2))
                        have q207 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q2.t
                        have q208 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q207 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q17 q17 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q140))
                        have q209 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q206 q208
                        have q210 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q209 (Param.r_eq q2)
                        have q211 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q205 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q210)
                        have q212 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q200 q201 q204 q211 q144
                        have q213 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q212
                        have q214 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q161 q165 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q213)
                        have q215 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q146 q214
                        have q216 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q102 q215
                        have q217 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q71 q216
                        have q218 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1
                        have q219 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490096520000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q218
                        let q220 := q149 + (q31 + OAI.NumberTheory.HeckeWeil.Money.scale 1013760000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)))
                        have q221 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q220 _ q219
                        have q222 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q154 _ q221
                        let q223 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490096520000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q220 + q154
                        have q224 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003249007604 6931 q223
                          (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490096520000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q220 + q154) 1 q222
                        have q225 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490096520000 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490076040000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                        have q226 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q225
                        have q227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q226
                        have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q220 _ q227
                        have q229 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q154 _ q228
                        let q230 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064980172560000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q220 + q154
                        have q231 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003249007604 10000 q223 q230 (Real.log
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q229
                        have q232 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q224 q231 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
                        have q233 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032494783490000 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032485389070000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                        have q234 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q233
                        have q235 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q234
                        have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q220 _ q235
                        have q237 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q154 _ q236
                        let q238 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032494783490000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q220 + q154
                        have q239 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003248538907 10000 q238 q230 (Real.log
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q237
                        have q240 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1
                        have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032494783490000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q240
                        have q242 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q220 _ q241
                        have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q154 _ q242
                        let q244 := OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032494783490000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q220 + q154
                        have q245 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003248538907 6932 q238 q244 1 q243
                        have q246 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q239 q245 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                        have q247 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q232 q246
                        have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490076040000 4707450000 (Real.log
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                        have q249 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q248
                        have q250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                          (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1) _ q249
                        have q251 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q220 _ q250
                        have q252 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q154 _ q251
                        let q253 := OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490076040000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q220
                        let q254 := q253 + q154
                        have q255 := OAI.NumberTheory.HeckeWeil.Money.payScale 495000 9510 q254 q244 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q252
                        have q256 := OAI.NumberTheory.HeckeWeil.Money.payScale 495000 4096 q254 (q253 + (q153 + (q103 + (OAI.NumberTheory.HeckeWeil.Money.scale 2027520000 (Real.log
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1013760000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))) (Real.log
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 2027520000 q154 _ q253 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2027520000 q104 _ q153 _
                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 2027520000 _ _ q103 _ q92)))
                        have q257 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
                        have q258 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q255 q256 q257
                        have q259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q22) _ q58
                        have q260 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2027520000 (Real.log
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 4 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1013760000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q259
                        have q261 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q153 _ q260
                        have q262 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q253 _ q261
                        have q263 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q253 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 _ q24 q153 q22 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1024000000 _ _ _ q22
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1024000000 _ q23 _ q22 q109)))
                        have q264 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q262 q263 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q17 (@Real.exp_pos _) q142)
                        have q265 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q258 q264
                        have q266 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q247 q265
                        have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 _ q43 q152 q15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ _ q42 q15
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10240000 q15)))
                        have q268 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q253 _ q267
                        have q269 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                          (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490076040000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ q32 q149 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ _ q31 _
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1013760000 10240000 _)))
                        have q270 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q42 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q15 + q152 + q24) _ q269
                        have q277 := fun (q271 : 0 < q14⁻¹) => have q275 := (fun (q272 : q14 ≤ 0) => have q273 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q14) q272 :);
                          (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q273 q271 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q275 :)
                        have q285 := fun (q278 : 0 < q14⁻¹ * (rate A l * Nat.cast j)) (q279 : 0 ≤ rate A l * Nat.cast j) => have q283 := (fun (q280 : q14⁻¹ ≤ 0) => have q281 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q280 q279 :);
                          (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q281 q278 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q283 :)
                        have q286 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 9 0
                        have q287 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
                        have q288 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (t A l j))
                        have q289 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q287 q288
                        have q290 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q289 hj
                        have q291 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q286 q290
                        have q292 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast j * rate A l) q14
                        have q293 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q292 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ _))
                        have q294 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q288 q293
                        have q295 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q294 (@And.right _ _ (@t_all X A l j))
                        have q296 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q291 q295
                        have q297 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ (@And.left _ _ (@rate_bounds X A l))
                        have q298 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast j)
                        have q299 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q298
                        have q300 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q297 q299
                        have q301 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q285 q296 q300
                        have q302 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q277 q301
                        have q303 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
                        have q304 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q14
                        have q305 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q303 q304
                        have q310 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10240000 10240000 q13
                        have q311 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q15) _ q310
                        have q312 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q152 _ q311
                        have q313 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ q312
                        let q314 := OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490076040000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q149 + q32)
                        have q315 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q314 _ q313
                        have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 _ q16 q152 q15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10240000 _ _ _ q15
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10240000 q15)))
                        have q317 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q314 _ q316
                        have q318 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q212
                        have q319 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.L A.u) 100
                        have q320 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _
                          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q303) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 _)) q303
                        have q321 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q4 99
                        have q322 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q320 q321
                        have q323 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q3 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q319 q322
                        have q324 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q323 q304
                        have q325 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q324 (@T_bounds X A l)
                        have q326 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q318 q325
                        have q327 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q315 q317 q326
                        have q329 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q18
                        have q333 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q170) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q18)
                        have q334 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3) _ q333
                        have q335 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q170
                        have q336 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q186 _ q335
                        have q337 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3) _ q336
                        have q343 := fun (q330 : q170 = q18) (q331 : q170 ≤ q3) => have q338 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q334 q337 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q330) :); have q341 := (fun
                          (q332 : q3 < q18) => have q339 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q170 q3 q337 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)) q331) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q3 q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)) q334 q332) :); have q340 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q338 q339 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q340 :) :);
                          (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q341 :)
                        have q344 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q343 q204 q211
                        have q345 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q329 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) q144 q344
                        have q346 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 _ _ q314 q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1024000000 _ _ q24 q19
                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 _ q152 q16 q19 q116))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1024000000 q314 _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 _ _ _ q8
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1024000000 q149 q75 q32 q8 q157))) q345
                        have q347 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2037760000 1024000000 (Real.log 1)
                        have q348 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q9 _ q347
                        have q349 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q32 _ q348
                        have q350 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                          (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490076040000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q349
                        let q351 := q16 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q20) + q24
                        have q352 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q351 _ q350
                        have q353 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490076040000 2048000000 (Real.log
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                        have q354 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q353
                        have q355 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                          (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1) _ q354
                        have q356 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q33 _ q355
                        have q357 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q351 _ q356
                        have q358 := OAI.NumberTheory.HeckeWeil.Money.payScale 1024000000 2
                          (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022518871703324 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032490076040000
                          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q33 + q351) (q34 + q351) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q357
                        have q359 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 _ q21 q16 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1024000000 _ _ q20 _
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1024000000 _)))
                        have q360 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ q359
                        have q361 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q358 q360
                        have q362 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                        have q363 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q362 2
                        have q369 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
                        have q370 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q369
                        have q376 := fun (q364 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                          (q365 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                          have q367 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q364 :); have q368 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _
                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _
                          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q365 :); have q374 := (fun (q366 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q371 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _
                          (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q370 q366 :); have q372 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q368 q371 :);
                          have q373 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q367 q372 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q373 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q374 :)
                        have q377 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q376 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                        have q378 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
                          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q363 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q377
                        have q379 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q352 q361 q378
                        have q380 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q346 q379
                        have q384 := fun (q1 : ¬100 ≤ T A l) => have q306 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q305 q1 :); have q307 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q306 :);
                          have q308 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q302 q307 :); have q309 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q268 q270 q308 :);
                          have q328 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q309 q327 :); have q381 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q328 q380 :);
                          have q382 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q266 q381 :); have q383 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q217 q382 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q383 :)
                        exact Classical.byContradiction q384)) hj (A.t_all l j).1

lemma J_bounds (l : ℕ) : ∀ᶠ j in atTop,
    j * A.rate l / 2 ≤ A.J l j ∧ (A.J l j : ℝ) ≤ j * A.rate l := by
  filter_upwards [A.H_ge l] with j hj
  exact ⟨le_trans (by (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q3 := rate A l * Nat.cast j
                       let q4 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1 * q3
                       let q5 := OAI.NumberTheory.HeckeWeil.Money.scale 7 q3
                       have q6 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q5 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 14 q4)
                       have q7 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27728 1) _ q6
                       let q8 : ℝ := Nat.cast (H A l j)
                       let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 14 q8
                       let q10 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 9 * q3
                       let q11 := q9 + (OAI.NumberTheory.HeckeWeil.Money.scale 10 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 40000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                       have q12 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q7
                       let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q4
                       let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 27728 1 + (q5 + q13)
                       let q15 := q14 + q11
                       let q16 := q5 + OAI.NumberTheory.HeckeWeil.Money.scale 14 q4
                       let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 27728 1 + q16
                       have q18 := OAI.NumberTheory.HeckeWeil.Money.payScale 7 2 q15 (q17 + q11) q4 q12
                       have q19 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q13 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 7 7 q3)
                       have q20 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27728 1) _ q19
                       have q21 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q20
                       have q22 := OAI.NumberTheory.HeckeWeil.Money.payScale 7 1 q15 (OAI.NumberTheory.HeckeWeil.Money.scale 27728 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 14 q3 + q13) + q11) q3 q21
                       have q23 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q18 q22 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 0 1 q3))
                       have q24 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10 10 q10
                       have q25 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q24
                       have q26 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q9 _ q25
                       have q27 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q14 _ q26
                       let q28 := OAI.NumberTheory.HeckeWeil.Money.scale 20 q10
                       let q29 := q28 + OAI.NumberTheory.HeckeWeil.Money.scale 40000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                       have q30 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10 q15 (q14 + (q9 + q29)) q10 q27
                       have q31 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 7 q15 _ q3 q21) q30 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ q5
                         (@OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 6 9 q3))
                       have q32 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast j * rate A l) 2
                       have q33 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast j) (rate A l)
                       have q34 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                       have q35 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q34
                       have q36 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 1 0
                       have q37 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q35 q36
                       have q38 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q33 q37
                       have q39 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)
                       have q40 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q38 q39
                       have q41 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q32 q40
                       have q42 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q41 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)
                       let q48 := OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + q16
                       let q49 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q8
                       let q50 := q49 + q29
                       let q51 := q48 + q50
                       have q52 := OAI.NumberTheory.HeckeWeil.Money.payScale 4 6931 q51 (q17 + q50) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ q17 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ _ q16 _
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 27724 _)))
                       have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40000 40000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                       have q54 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ q53
                       have q55 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q49 _ q54
                       have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q48 _ q55
                       have q57 := OAI.NumberTheory.HeckeWeil.Money.payScale 4 10000 q51 (q48 + (q49 + (q28 + OAI.NumberTheory.HeckeWeil.Money.scale 80000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (Real.log
                         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q56
                       have q58 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q52 q57 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
                       have q59 := OAI.NumberTheory.HeckeWeil.Money.payScale 4 6932 q51 (OAI.NumberTheory.HeckeWeil.Money.scale 27732 1 + q16 + q50) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27728 q48 _ q50 _
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27728 _ _ q16 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 27728 _)))
                       have q60 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q57 q59 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                       have q61 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q58 q60
                       have q62 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)
                       have q63 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 6 9 q3
                       have q66 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 0 1 q3
                       have q71 := fun (q64 : 0 < q4) => have q69 := (fun (q65 : q3 ≤ 0) => have q67 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q66 q65 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q67 q64 :) :);
                         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q69 :)
                       have q72 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)
                       have q76 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 7 1
                       have q77 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                       have q78 := (by norm_num : (@Eq ℝ (Nat.cast 7 / 10 ^ 1) (Nat.cast 7 * (10 ^ 1)⁻¹) :))
                       have q79 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 6
                       have q80 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 1
                       have q81 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
                       have q82 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                       have q83 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 q81 q82
                       have q84 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 0
                       have q85 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.po1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)
                       have q86 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q84 q85
                       have q87 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q83 q86
                       have q88 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q80 q87
                       have q89 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q88
                       have q90 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 9 0
                       have q91 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q89 q90
                       have q92 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q79 q91
                       have q93 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 6 0 0 9 6 9 rfl
                       have q94 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q92 q93
                       have q95 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q78 q94
                       have q96 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q76 q95
                       have q97 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q96 q33
                       have q98 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q97 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)
                       have q99 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q98 hj
                       have q103 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10 _ _ q17 q10 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10 _ q29 _ q10 q25))
                         (@OAI.NumberTheory.HeckeWeil.Money.payRight 10 _ q11 q17 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10 _ q9 _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 10 q8))) q99
                       have q107 := fun (q1 : ¬Nat.cast j * rate A l / 2 ≤ Nat.cast (H A l j)) => have q43 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q42 q1 :); have q44 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q43 :);
                         have q45 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 14 _ _ q14 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14 _ q9 q29 q8
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 14 q8))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14 q14 q17 _ q4 q7) q44 :); have q46 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q31 q45 :);
                         have q47 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q23 q46 :); have q73 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q72 q44 :); have q74 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q71 q73 :);
                         have q75 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q63 q74 :); have q100 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q75 q99 :);
                         have q101 := (OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q62 q100 :); have q102 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q17 _ q50 _
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ q16 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27728 4 _))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 q50 _ q17 q8
                         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q49 _ q29 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q8))) q101 :); have q104 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q102 q103 :);
                         have q105 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q61 q104 :); have q106 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q47 q105 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q106 :)
                       exact Classical.byContradiction q107)) (Nat.cast_le.mpr <| A.H_le l j), A.J_le l j⟩

lemma tendsto_H (l : ℕ) : Tendsto (A.H l) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := A.u.base
                                                             let q3 := Real.log (Nat.cast (Param.r q2))
                                                             let q4 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                                             let q5 := Real.log q4
                                                             have q6 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1024000000 q5
                                                             have q7 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q6
                                                             let q8 := Real.log q3
                                                             let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 q8
                                                             let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 2048000000 (Real.log 1) + q9
                                                             have q11 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q7
                                                             have q12 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                               (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032894467560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q11
                                                             let q13 := q4 ^ 100
                                                             let q14 := Real.log q13
                                                             let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 10240000 q14
                                                             let q16 : ℝ := Nat.cast q2.t
                                                             let q17 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q16
                                                             let q18 := Real.log q17
                                                             let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 q18
                                                             let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q19
                                                             let q21 := Real.log q16
                                                             let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 q21
                                                             let q23 := q22 + OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log (Real.exp
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
                                                             let q24 := q15 + q20 + q23
                                                             have q25 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ q12
                                                             let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q5
                                                             let q27 := q26 + OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                                             let q28 := q10 + q27
                                                             let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032894467560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q28
                                                             let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 q5 + OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                                             let q31 := q10 + q30
                                                             let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032894467560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q31
                                                             have q33 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000 100 (q29 + q24) (q32 + q24) q5 q25
                                                             have q34 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q29 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 _ _ q23 q14
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10240000 q15 _ q20 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10240000 10240000 q14)))
                                                             have q35 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q33 q34 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q14 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q4 100))
                                                             have q36 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 10240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                             have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032894467560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q36
                                                             have q38 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q28 _ q37
                                                             let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000 q14
                                                             let q40 := q39 + q20
                                                             let q41 := q40 + q23
                                                             have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q38
                                                             let q43 := OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032894467560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q28
                                                             let q44 := q43 + q41
                                                             have q45 := OAI.NumberTheory.HeckeWeil.Money.payScale 1024000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q44
                                                               (q29 + q41) 1 q42
                                                             have q46 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1024000000 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                             have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                                                               (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032894467560000 (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q46
                                                             have q48 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                               (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1) _ q47
                                                             have q49 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q28 _ q48
                                                             have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q49
                                                             have q51 := OAI.NumberTheory.HeckeWeil.Money.payScale 1024000000 1 q44
                                                               (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 2048000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032894467560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q28 + q41)
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q50
                                                             have q52 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q45 q51 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                             have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1024000000 1024000000 (Real.log (Real.exp
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                             have q54 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q22 _ q53
                                                             have q55 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q54
                                                             have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q40 _ q55
                                                             have q57 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ q56
                                                             have q58 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q50 q57 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                             have q59 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q52 q58
                                                             have q60 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q35 q59
                                                             have q61 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                               (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032894467560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2048000000 q10 _ q27 _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2048000000 _ _ q9 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2048000000 2048000000 _)))
                                                             let q62 := q22 + OAI.NumberTheory.HeckeWeil.Money.scale 2048000000 (Real.log (Real.exp
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                             have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q40 + (q62 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _ q61
                                                             have q64 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ Real.log_one
                                                             have q65 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 2048000000 _) q63 q64
                                                             have q66 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1024000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
                                                             have q67 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q66
                                                             have q68 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q62 _ q67
                                                             have q69 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q40 _ q68
                                                             let q70 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000000 (Real.log 1) + q9
                                                             let q71 := OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032894467560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q70 + q27)
                                                             have q72 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ q69
                                                             let q73 := q40 + (q62 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
                                                             have q74 := OAI.NumberTheory.HeckeWeil.Money.payScale 1024000000 1 (q71 + q73) (q71 + (q40 + (q62 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))) (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q72
                                                             have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1024000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
                                                             have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q75
                                                             have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q62 _ q76
                                                             have q78 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q40 _ q77
                                                             have q79 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ q78
                                                             have q80 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q74 q79
                                                             have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1024000000 1024000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                                             have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q26 _ q81
                                                             have q83 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q70 _ q82
                                                             have q84 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                               (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032894467560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q83
                                                             have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q73 _ q84
                                                             have q86 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q80 q85 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                                             have q87 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q65 q86
                                                             have q88 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032892419560000 2048000000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q88
                                                             have q90 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                               (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1) _ q89
                                                             let q91 := OAI.NumberTheory.HeckeWeil.Money.scale 3072000000 (Real.log 1) + q9
                                                             let q92 := q26 + OAI.NumberTheory.HeckeWeil.Money.scale 2048000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                                                             let q93 := q91 + q92
                                                             have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q93 _ q90
                                                             have q95 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q73 _ q94
                                                             let q96 := OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032892419560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q93
                                                             have q97 := OAI.NumberTheory.HeckeWeil.Money.payScale 1024000000 2 (q96 + q73)
                                                               (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032894467560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q93 + q73) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q95
                                                             have q98 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3072000000 1024000000 (Real.log 1)
                                                             have q99 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q9 _ q98
                                                             have q100 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q92 _ q99
                                                             have q101 := OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 q93 (q70 + q92)
                                                               (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032894467560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (Real.log 1) q100
                                                             have q102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q73 _ q101
                                                             have q103 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q97 q102
                                                             have q104 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q75
                                                             have q105 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q62 _ q104
                                                             have q106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q40 _ q105
                                                             have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q96 _ q106
                                                             have q108 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q103 q107 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                             let q109 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q21 + OAI.NumberTheory.HeckeWeil.Money.scale 2048000000 (Real.log (Real.exp
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                             let q110 := q109 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))
                                                             have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q110 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 _ q20 q39 _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1024000000 _ _ q19 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1024000000 _)))
                                                             have q112 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q96 _ q111
                                                             have q113 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1024000000 q21
                                                             have q114 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2048000000 (Real.log (Real.exp
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q113
                                                             have q115 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q114
                                                             have q116 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q40 _ q115
                                                             have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q96 _ q116
                                                             have q118 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q112 q117
                                                             have q119 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1024000000 1024000000 q18
                                                             have q120 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q119
                                                             have q121 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q39 _ q120
                                                             have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q110 _ q121
                                                             have q123 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q96 _ q122
                                                             have q133 := fun (q124 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q125 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q127 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q124 :);
                                                               have q128 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q125 :); have q131 := (fun (q126 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                                                               have q129 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q128 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _))
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q126) :); have q130 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q127 q129 :);
                                                               (OAI.NumberTheory.HeckeWeil.Money.crash _ q130 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q131 :)
                                                             have q134 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q133 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                             have q135 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                                             have q136 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                                             have q137 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                             have q138 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                                             have q139 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q138 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
                                                               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                             have q140 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q136 q139
                                                             have q141 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q140 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                                             have q142 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q135 q141
                                                             have q143 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q142
                                                             have q144 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q16
                                                             have q145 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q143 q144
                                                             have q146 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q145 (Param.t_big q2)
                                                             have q147 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q146
                                                             have q148 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q134 q147
                                                             have q149 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q148
                                                             have q150 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q118 q123 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q149)
                                                             have q151 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q108 q150
                                                             have q152 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q87 q151
                                                             have q153 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q60 q152
                                                             have q154 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1024000000 q8
                                                             have q155 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3072000000 (Real.log 1)) _ q154
                                                             have q156 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q92 _ q155
                                                             have q157 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                               (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032892419560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q156
                                                             let q158 := q39 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 2048000000 q18)
                                                             let q159 := q158 + q110
                                                             have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q159 _ q157
                                                             have q161 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1024000000 _ _ _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 q27 q92 _ _ q82))) q160
                                                             let q163 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q4
                                                             let q164 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q3
                                                             let q166 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q16)
                                                             let q170 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q166
                                                             let q171 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q17 + q170
                                                             let q172 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q3 + q163 + q171
                                                             let q173 := q164 + q163 + q171
                                                             have q174 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q172 q173 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q3
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q164 q163 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q3)))
                                                             let q175 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q4
                                                             have q176 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q172 (q175 + q171) q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q171 q4
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q163 _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)))
                                                             have q178 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q17
                                                             have q179 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q170 _ q178
                                                             have q180 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q175 _ q179
                                                             have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q166
                                                             let q182 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q17
                                                             have q183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q182 _ q181
                                                             have q184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q175 _ q183
                                                             have q188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q164 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)
                                                             have q189 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q171 _ q188
                                                             have q196 := fun (q162 : q163 = q164) (q165 : q166 = q17) (q167 : q166 ≤ q3) (q168 : 0 < q17) => have q177 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q174 q176
                                                               (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q162) :); have q185 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q180 q184
                                                               (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q165) :); have q186 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q177 q185 :);
                                                               have q187 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q184 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q175 _ _ q3
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q164 _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q3))) q167 :); have q194 := (fun (q169 : q4 ≤ 0) =>
                                                               have q190 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q189 (OAI.NumberTheory.HeckeWeil.Money.payZero 1 q173) q169 :);
                                                               have q191 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q17 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q171 _ q17 q179) q168) q190 :); have q192 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q187 q191 :);
                                                               have q193 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q186 q192 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q193 :) :);
                                                               (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q194 :)
                                                             have q197 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q3
                                                             have q198 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q16 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q199 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                                             have q200 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q198 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q199)
                                                             have q201 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q16 q199
                                                             have q202 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r q2))
                                                             have q203 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 q2.t
                                                             have q204 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q203 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                                               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q16 q16 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q144))
                                                             have q205 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q202 q204
                                                             have q206 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q205 (Param.r_eq q2)
                                                             have q207 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q201 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q206)
                                                             have q208 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q196 q197 q200 q207 q148
                                                             have q209 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q208
                                                             have q210 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q161 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1024000000 _ _ q159 q5
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 _ _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 q27 q30 _ q5 q7)))
                                                               (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q209)
                                                             have q211 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1
                                                             have q212 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032892419560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q211
                                                             let q213 := OAI.NumberTheory.HeckeWeil.Money.scale 3072000000 (Real.log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q8 + q30
                                                             have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q213 _ q212
                                                             have q215 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q159 _ q214
                                                             let q216 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032892419560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q213 + q159
                                                             have q217 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003289240932 6931 q216
                                                               (OAI.NumberTheory.HeckeWeil.Money.scale 70973440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032892419560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q213 + q159) 1 q215
                                                             have q218 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032892419560000 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032892409320000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q219 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q218
                                                             have q220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q219
                                                             have q221 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q213 _ q220
                                                             have q222 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q159 _ q221
                                                             let q223 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065784828880000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q213 + q159
                                                             have q224 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003289240932 10000 q216 q223
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q222
                                                             have q225 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q217 q224 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
                                                             have q226 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q210 q225
                                                             have q227 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032897164570000 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032887664310000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q227
                                                             have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q228
                                                             have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q213 _ q229
                                                             have q231 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q159 _ q230
                                                             let q232 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032897164570000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q213 + q159
                                                             have q233 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003288766431 10000 q232 q223
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q231
                                                             have q234 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1
                                                             have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032897164570000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q234
                                                             have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q213 _ q235
                                                             have q237 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q159 _ q236
                                                             let q238 := OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032897164570000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q213 + q159
                                                             have q239 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003288766431 6932 q232 q238 1 q237
                                                             have q240 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q233 q239 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                             have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032892409320000 4755250000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q242 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q241
                                                             have q243 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                               (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1) _ q242
                                                             have q244 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q213 _ q243
                                                             have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q159 _ q244
                                                             let q246 := OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032892409320000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q213
                                                             let q247 := q246 + q159
                                                             have q248 := OAI.NumberTheory.HeckeWeil.Money.payScale 250000 19021 q247 q238 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q245
                                                             have q249 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q246 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 q110 _ q158 _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 _ _ q109 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1024000000 _ _ _ _ q66)))
                                                             have q250 := OAI.NumberTheory.HeckeWeil.Money.payScale 250000 4096 q247 (q246 + (q158 + (q109 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q249
                                                             have q251 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                             have q252 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q248 q250 q251
                                                             have q253 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q240 q252
                                                             have q254 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q226 q253
                                                             have q255 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q21) _ q53
                                                             have q256 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1024000000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q255
                                                             have q257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q158 _ q256
                                                             have q258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q246 _ q257
                                                             have q259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q246 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 _ q23 q158 q21
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1024000000 _ _ _ q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1024000000 _ q22 _ q21 q113)))
                                                             have q260 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q258 q259 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q16 (@Real.exp_pos _) q146)
                                                             have q261 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q17
                                                             have q265 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q166) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q17)
                                                             have q266 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3) _ q265
                                                             have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q166
                                                             have q268 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q182 _ q267
                                                             have q269 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3) _ q268
                                                             have q275 := fun (q262 : q166 = q17) (q263 : q166 ≤ q3) => have q270 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q266 q269
                                                               (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q262) :); have q273 := (fun (q264 : q3 < q17) => have q271 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q166 q3 q269 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)) q263)
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q3 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)) q266 q264) :);
                                                               have q272 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q270 q271 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q272 :) :);
                                                               (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q273 :)
                                                             have q276 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q275 q200 q207
                                                             have q277 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q261 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) q148 q276
                                                             have q278 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 _ _ q246 q18
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1024000000 _ q158 q23 q18 q121)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1024000000 q246 _ _ q8
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1024000000 q213 _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1024000000 _ q91 q30 q8 q155))) q277
                                                             have q279 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q260 q278
                                                             have q280 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10240000 10240000 q14
                                                             let q281 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q19
                                                             have q282 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q281 _ q280
                                                             have q283 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q282
                                                             let q284 := q91 + q30
                                                             have q285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                               (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032892409320000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q284) _ q283
                                                             have q286 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032892409320000 10240000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q287 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q286
                                                             have q288 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                               (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1) _ q287
                                                             have q289 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q284 _ q288
                                                             let q290 := q15 + q281 + q23
                                                             have q291 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q290 _ q289
                                                             have q292 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q13
                                                             have q293 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
                                                             have q294 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q208
                                                             let q297 : ℝ := Nat.cast (T A l)
                                                             let q298 := q297 + -OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0
                                                             let q300 := max q298 0
                                                             have q304 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
                                                             have q305 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) _ q304
                                                             have q306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q297) _ q305
                                                             let q307 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q298
                                                             let q308 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q13
                                                             let q309 := q307 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q300 + q308)
                                                             have q310 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q309 _ q306
                                                             have q311 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q310
                                                             have q312 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
                                                             have q313 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) _ q312
                                                             have q314 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q297) _ q313
                                                             have q315 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q309 _ q314
                                                             have q317 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q309 q297
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q297 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q297))) q315
                                                             have q319 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q300
                                                             have q320 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q308 _ q319
                                                             have q321 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q307 _ q320
                                                             let q322 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q297 + (OAI.NumberTheory.HeckeWeil.Money.scale 2
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q323 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q322 _ q321
                                                             have q327 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q300) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q13)
                                                             have q328 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q307 _ q327
                                                             have q329 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q322 _ q328
                                                             have q335 := fun (q295 : -OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 = -OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) (q296 : q298 = q298) (q299 : q298 ≤ q300)
                                                               (q301 : q13 ≤ q297) (q302 : q300 ≤ 0) => have q316 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q311 q315 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q295) :);
                                                               have q318 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q317 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q309 _ _ q298
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q307 _ _ q298 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q298))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q296) :);
                                                               have q324 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q309 _ _ q298
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q307 _ _ q298 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q298))) q323 q299 :);
                                                               have q325 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q318 q324 :); have q326 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q316 q325 :);
                                                               have q330 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q329 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q322 _ _ q297
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q297 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q297))) q301 :); have q333 := (fun
                                                               (q303 : OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 < q13) => have q331 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q330
                                                               (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ q306)
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q13 q328) q303) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q300 _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q309 _ _ q300 q321) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q302)) :);
                                                               have q332 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q326 q331 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q332 :) :);
                                                               (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q333 :)
                                                             have q336 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (-OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
                                                             have q337 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q298
                                                             have q338 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.L A.u) 100
                                                             have q339 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
                                                             have q340 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q4
                                                               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
                                                               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 _)) q339
                                                             have q341 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q4 99
                                                             have q342 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q340 q341
                                                             have q343 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q3 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q338 q342
                                                             have q344 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q297
                                                             have q345 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q343 q344
                                                             have q346 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q345 (@T_bounds X A l)
                                                             have q347 := OAI.NumberTheory.HeckeWeil.Money.Translate.nsub (T A l) 2
                                                             have q348 := OAI.NumberTheory.HeckeWeil.Money.Translate.rsub q297 (Nat.cast 2)
                                                             have q349 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                                                             have q350 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q349
                                                             have q351 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q344 q350
                                                             have q352 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q348 q351
                                                             have q353 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q352 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0)
                                                             have q354 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q347 q353
                                                             have q355 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_lt _ _ _ _ OAI.NumberTheory.HeckeWeil.Money.Translate.nzero q354
                                                             have q361 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2048000000 1024000000 (Real.log 1)
                                                             have q362 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q9 _ q361
                                                             have q363 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q30 _ q362
                                                             have q364 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                               (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032892419560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q363
                                                             have q365 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q290 _ q364
                                                             have q366 := OAI.NumberTheory.HeckeWeil.Money.payScale 1024000000 2
                                                               (OAI.NumberTheory.HeckeWeil.Money.scale 70983680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022797728899692 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1024000000
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032892419560000
                                                               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q31 + q290) (q32 + q290) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2048000000 _ q32 q290 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2048000000 _ _ q31 _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 2048000000 _ _ _ _ q89)))
                                                             have q367 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1024000000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                             have q368 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q19 _ q367
                                                             have q369 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q15 _ q368
                                                             have q370 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q369
                                                             have q371 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q32 _ q370
                                                             have q372 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q366 q371
                                                             have q373 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                             have q374 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q373 2
                                                             have q380 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
                                                             have q381 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q380
                                                             have q387 := fun (q375 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q376 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q378 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q375 :);
                                                               have q379 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _)))
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q376 :); have q385 := (fun (q377 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q382 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q381 q377 :); have q383 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q379 q382 :);
                                                               have q384 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q378 q383 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q384 :) :);
                                                               (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q385 :)
                                                             have q388 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q387 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                             have q389 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
                                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q374 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q388
                                                             have q390 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q365 q372 q389
                                                             have q395 := fun (q1 : ¬0 < T A l - 2) => have q356 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q355 q1 :);
                                                               have q357 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q356 :); have q358 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q335 q336 q337
                                                               (OAI.NumberTheory.HeckeWeil.Money.DB.maxA q298 0) q346 q357 :); have q359 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q292 _ _ _ q293 q294 q358 :);
                                                               have q360 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q285 q291 q359 :); have q391 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q360 q390 :);
                                                               have q392 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q279 q391 :); have q393 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q254 q392 :);
                                                               have q394 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q153 q393 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q394 :)
                                                             exact Classical.byContradiction q395))) (A.tendsto_t l)

lemma tendsto_J (l : ℕ) : Tendsto (A.J l) atTop atTop :=
  tendsto_atTop_mono (A.H_le l) (A.tendsto_H l)

variable [NNData]

lemma N_le (l j : ℕ) : A.N l j ≤ X.e * A.J l j :=
  le_trans (Nat.sub_le ..) (Nat.mul_le_mul_left _ (A.H_le l j))

lemma N_bounds (l : ℕ) : ∀ᶠ j in atTop,
    (X.e : ℝ) * j * A.rate l / 2 ≤ A.N l j ∧
    (A.N l j : ℝ) ≤ (X.e : ℝ) * j * A.rate l := by
  filter_upwards [A.H_ge l, (A.tendsto_H l).eventually (eventually_ge_atTop 10)]
    with j hj hj'
  constructor
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 : ℝ := Nat.cast (AV.e X)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := q2 * Nat.cast j * rate A l / 2
     let q5 := H A l j
     let q6 := AV.e X * q5
     have q7 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 180246 14 1
     have q8 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40 q2) _ q7
     let q9 := rate A l * (Nat.cast j * q2)
     let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 7 q9
     let q11 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1 * q9
     let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 14 q11
     let q13 := Nat.cast q5 * q2
     let q14 := q10 + (q12 + OAI.NumberTheory.HeckeWeil.Money.scale 14 q13)
     have q15 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q14 _ q8
     let q16 := q13 + -1
     let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 14 q16
     let q18 := max q16 0
     let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 14 q18
     let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 14 (-1) + (q17 + q19)
     let q21 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6 9 * q9
     let q22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0 * q2
     let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q22
     let q24 := OAI.NumberTheory.HeckeWeil.Money.scale 260000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 10 q21 + q23)
     let q25 := q20 + q24
     have q26 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q15
     have q27 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q26
     let q28 := OAI.NumberTheory.HeckeWeil.Money.scale 180260 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40 q2
     have q29 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q28 + q14) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14 q20 _ q24 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 14 14 _)))
     have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (-1)
     have q31 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q27 q29 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q30)
     have q32 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 14 _ _ q10 q13 (@OAI.NumberTheory.HeckeWeil.Money.payRight 14 _ _ q12 q13
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 14 q13)))
     have q33 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q32
     have q34 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q33 q29
     have q35 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 14 (-1)) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14 q17 _ q19 q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 14 14 q16))
     have q36 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ q35
     let q37 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q13
     let q38 := q10 + (q12 + q37)
     let q39 := q28 + q38
     have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q39 _ q36
     have q41 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q16
     have q42 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q34 q40 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q41)
     have q43 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 14 _ _ q10 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14 _ q12 q37 q11
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 14 q11)))
     let q44 := OAI.NumberTheory.HeckeWeil.Money.scale 14 (-1) + (OAI.NumberTheory.HeckeWeil.Money.scale 28 q16 + q19)
     let q45 := q44 + q24
     have q46 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ q43
     let q47 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q11 + q37
     let q48 := q10 + q47
     let q49 := q28 + q48
     let q50 := q49 + q45
     have q51 := OAI.NumberTheory.HeckeWeil.Money.payScale 7 2 q50 (q39 + q45) q11 q46
     have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 7 q48 _ q28 q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7 q10 _ q47 q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 7 7 q9)))
     have q53 := OAI.NumberTheory.HeckeWeil.Money.payScale 7 1 q50 (q28 + (OAI.NumberTheory.HeckeWeil.Money.scale 14 q9 + q47) + q45) q9 q52
     have q54 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q51 q53 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 0 1 q9))
     have q55 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q42 q54
     have q56 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q31 q55
     have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10 10 q21
     have q58 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q57
     have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 260000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q58
     have q60 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q59
     have q61 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q49 _ q60
     let q62 := OAI.NumberTheory.HeckeWeil.Money.scale 20 q21
     let q63 := OAI.NumberTheory.HeckeWeil.Money.scale 260000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q62 + q23)
     let q64 := q44 + q63
     let q65 := q49 + q64
     have q66 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10 q50 q65 q21 q61
     have q67 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 7 q50 _ q9 q52) q66 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ q10 (@OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 6 9 q9))
     have q68 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q64 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40 _ q28 q48 q2 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40 _ _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40 q2)))
     let q69 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q2
     let q70 := OAI.NumberTheory.HeckeWeil.Money.scale 180260 1 + q69
     let q71 := q70 + q48
     let q72 := q71 + q64
     have q73 := OAI.NumberTheory.HeckeWeil.Money.payScale 4 10 q72 q65 q2 q68
     have q74 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q62 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 4 q22)
     have q75 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 260000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q74
     have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q75
     have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ q76
     let q78 := q62 + OAI.NumberTheory.HeckeWeil.Money.scale 8 q22
     let q79 := OAI.NumberTheory.HeckeWeil.Money.scale 260000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q78
     have q80 := OAI.NumberTheory.HeckeWeil.Money.payScale 4 1 q72 (q71 + (q44 + q79)) q22 q77
     have q81 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 9 0 q2
     have q82 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q73 q80 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q81)
     have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 14 14 q18
     have q84 := OAI.NumberTheory.HeckeWeil.Money.payRight 14 q19 (OAI.NumberTheory.HeckeWeil.Money.scale 28 q18) q17 q18 q83
     have q85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 14 (-1)) _ q84
     have q86 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q79 _ q85
     have q87 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ q86
     have q88 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 14 _ _ q71 q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14 q20 q44 q79 q16 q35)) q87
       (OAI.NumberTheory.HeckeWeil.Money.DB.maxA q16 0)
     have q89 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q82 q88
     have q90 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q67 q89
     have q91 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q56 q90
     have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q70 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 14 q47 _ q10 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14 _ q12 q37 q11
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 14 q11)))
     let q93 := q20 + q79
     have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q93 _ q92
     have q95 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
     have q96 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q95
     have q97 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 1 0
     have q98 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q96 q97
     have q99 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q9 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q2 _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ _)) q98
     have q100 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q9 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)
     have q101 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q99 q100
     have q102 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv _ _) q101
     have q103 := OAI.NumberTheory.HeckeWeil.Money.Translate.nsub q6 1
     have q104 := OAI.NumberTheory.HeckeWeil.Money.Translate.rsub (Nat.cast q6) (Nat.cast 1)
     have q105 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul (AV.e X) q5
     have q106 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q2 (Nat.cast q5)
     have q107 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q105 q106
     have q108 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
     have q109 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ 1 q108
     have q110 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q107 q109
     have q111 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q104 q110
     have q112 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q111 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0)
     have q113 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q103 q112
     have q114 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q102 q113
     have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q93 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 180206 _ q70 q38 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 180206 _ _ q69 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 54 180206 _)))
     let q119 := OAI.NumberTheory.HeckeWeil.Money.scale 54 1 + q69 + q38
     let q120 := q119 + q93
     have q121 := OAI.NumberTheory.HeckeWeil.Money.payScale 26 6931 q120 (q70 + q38 + q93) 1 q118
     have q122 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 260000 q79 _ q20 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 260000 _ _ q78 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 260000 260000 _)))
     have q123 := OAI.NumberTheory.HeckeWeil.Money.payScale 26 10000 q120 (q119 + (q20 + (OAI.NumberTheory.HeckeWeil.Money.scale 520000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q78))) (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q122
     have q124 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q121 q123 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
     have q125 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 54 180232 1
     have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q69 _ q125
     have q127 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q126
     have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q93 _ q127
     let q129 := OAI.NumberTheory.HeckeWeil.Money.scale 180286 1 + q69
     let q130 := q129 + q38
     have q131 := OAI.NumberTheory.HeckeWeil.Money.payScale 26 6932 q120 (q130 + q93) 1 q128
     have q132 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q123 q131 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q133 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q124 q132
     have q135 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ _ q10 q13 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 q37 _ q12 q13
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q13)))
     let q136 := q20 + q63
     have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q136 _ q135
     have q138 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)
     have q139 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
     have q140 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast q5)
     have q141 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q139 q140
     have q142 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q141 hj'
     have q143 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
     have q144 := OAI.NumberTheory.HeckeWeil.Money.Lift.le _ _ _ _ _ q138 q106 q142 q143
     have q145 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 _ q93 q130 q22 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 q63 q79 q20 q22 q75)) q137 q144
     have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 180246 40 1
     have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q69 _ q146
     let q148 := q10 + (q12 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q13)
     have q149 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q148 _ q147
     have q150 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q136 _ q149
     have q151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 180246 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40 q2)
     have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q148 _ q151
     have q153 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q136 _ q152
     have q154 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
     have q155 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_lt _ _ _ _ OAI.NumberTheory.HeckeWeil.Money.Translate.nzero (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
     have q156 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q155 (AV.e_pos X)
     have q157 := OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q154 q156
     have q158 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q150 q153 q157
     let q159 := OAI.NumberTheory.HeckeWeil.Money.scale 180246 1 + OAI.NumberTheory.HeckeWeil.Money.scale 40 q2
     have q160 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q159 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10 _ _ q10 q13 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10 _ _ q12 q13
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 10 q13)))
     have q161 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q160
     have q162 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q2 _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q21
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ _ q2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q9 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ _ q2)))
     have q163 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 7 1
     have q164 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q165 := (by norm_num : (@Eq ℝ (Nat.cast 7 / 10 ^ 1) (Nat.cast 7 * (10 ^ 1)⁻¹) :))
     have q166 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 6
     have q167 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 1
     have q168 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 q139 q108
     have q169 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 0
     have q170 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.po1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0)
     have q171 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q169 q170
     have q172 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q168 q171
     have q173 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q167 q172
     have q174 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q173
     have q175 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 9 0
     have q176 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q174 q175
     have q177 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q166 q176
     have q178 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 6 0 0 9 6 9 rfl
     have q179 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q177 q178
     have q180 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q165 q179
     have q181 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q163 q180
     have q182 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast j) (rate A l)
     have q183 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q181 q182
     have q184 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q183 q140
     have q185 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q184 hj
     have q186 := OAI.NumberTheory.HeckeWeil.Money.Lift.le _ _ _ _ _ q162 q106 q185 q143
     have q187 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10 q25 q136 _ q21 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10 q24 q63 q20 q21 q59)) q161 q186
     have q188 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q158 q187
     have q189 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q145 q188
     have q192 := fun (q1 : ¬q4 ≤ Nat.cast (q6 - 1)) => have q115 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q114 q1 :); have q116 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q115 :);
       have q117 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q87 q94 q116 :); have q134 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q117 q133 :); have q190 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q134 q189 :);
       have q191 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q91 q190 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q191 :)
     exact @id (q4 ≤ Nat.cast (N A l j)) (Classical.byContradiction q192))
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 : ℝ := Nat.cast (N A l j)
     let q3 : ℝ := Nat.cast (AV.e X)
     let q4 := rate A l
     let q5 : ℝ := Nat.cast (J A l j)
     let q6 := q5 * q3
     let q7 := Real.log q6
     let q8 := Real.log q4
     have q9 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q8) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q7)
     let q10 := Real.log q5
     let q11 := Real.log (q4 * Nat.cast j)
     let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q11
     let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q10 + q12
     have q14 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q13 _ q9
     let q15 := Real.log (Nat.cast j * q3)
     let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q15 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (Nat.cast j))
     let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q3)
     let q18 := q4 * (Nat.cast j * q3)
     let q19 := Real.log q18
     let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q19
     let q21 := q17 + q20
     let q22 := q16 + q21
     have q23 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q22 _ q14
     have q24 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q12 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q10)
     let q25 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q10
     let q26 := q25 + q12
     let q27 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q7
     let q28 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q8 + q27
     have q29 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q13 q26 q28 q10 q24
     have q30 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q22 _ q29
     have q31 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log q3)
     have q32 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q20 _ q31
     have q33 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q32
     have q34 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q28 + q26) _ q33
     have q35 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q30 q34
     have q36 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ (@And.left _ _ (@rate_bounds X A l))
     have q37 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast j)
     have q38 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q37
     have q39 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
     have q40 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q38 q39
     have q41 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q36 q40
     have q42 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q18 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q4 q4
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ q4))
     have q46 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul (AV.e X) (J A l j)
     have q47 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 q5
     have q48 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q46 q47
     have q49 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q48
     have q50 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q49 (@N_le X A _ l j)
     have q55 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q25 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q11)
     have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ q55
     let q57 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log q3) + q20
     let q58 := q16 + q57
     have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _ q56
     have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q8)
     let q61 := q25 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q11
     have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q61 _ q60
     have q63 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _ q62
     have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log (Nat.cast j))
     have q65 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q15) _ q64
     have q66 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q57 _ q65
     let q67 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q8 + q27 + q61
     have q68 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q66
     have q69 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q63 q68
     have q77 := fun (q70 : 0 < q6) (q71 : 0 ≤ q3) => have q75 := (fun (q72 : q5 ≤ 0) => have q73 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q72 q71 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q73 q70 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q75 :)
     have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (Nat.cast j))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q15)
     have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q21 _ q83
     have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q84
     have q93 := fun (q86 : 0 < q4 * Nat.cast j) (q87 : 0 ≤ q4) => have q91 := (fun (q88 : @LE.le ℝ _ (Nat.cast j) 0) => have q89 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q87 q88 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q89 q86 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q91 :)
     have q102 := fun (q95 : 0 < q6) (q96 : 0 ≤ q5) => have q100 := (fun (q97 : q3 ≤ 0) => have q98 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q96 q97 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q98 q95 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q100 :)
     have q103 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)
     have q110 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q17 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q19)
     have q111 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q110
     have q112 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q28 + q61) _ q111
     let q117 := q16 + (q17 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q19)
     have q118 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q117 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q61 q28 q10 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q25 _ q10
       (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q10)))
     have q119 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q10) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q11)
     have q120 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ q119
     have q121 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q117 _ q120
     have q123 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q18
     let q127 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q6
     have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q127 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q18)
     have q129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2) _ q128
     let q130 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q18
     have q131 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q130 + q127) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2)
     have q133 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q130 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q6)
     have q134 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q2) _ q133
     have q135 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q6) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q18)
     have q136 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q2) _ q135
     have q142 := fun (q124 : q18 < q2) (q125 : q2 ≤ q6) => have q132 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q129 q131 q124 :); have q140 := (fun (q126 : q6 ≤ q18) =>
       have q137 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q134 q136 q126 :); have q138 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q137 (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q2 q6
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q2 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q127 _ q6
       (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q6))) q125) :); have q139 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q132 q138 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q139 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q140 :)
     have q149 := fun (q1 : ¬q2 ≤ q3 * Nat.cast j * q4) => have q43 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q42 q1 :); have q44 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q43 :);
       have q45 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q41 q44 :); have q51 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q45 q50 :); have q52 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q51 :);
       have q53 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q52 :); have q54 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q23 q35 q53 :); have q78 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q77 q51 q39 :);
       have q79 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q78 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le q5 _ q5 _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ q4)) (@J_le X A l j)) :); have q80 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q79 :); have q81 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q80 :);
       have q82 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q59 q69 q81 :); have q94 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q93 q79 q36 :); have q104 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q102 q51 q103 :);
       have q105 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q94 q104 :); have q106 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q105 :); have q107 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payPlus 1 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q22 _ q67 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q16 _ q21 _ q65)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q67 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q21 q57 _ _ q32))) q85 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q106) :); have q108 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q82 q107 :);
       have q109 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q54 q108 :); have q113 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ (@And.left _ _ (@rate_bounds X A l)) q105 :);
       have q114 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q113 :); have q115 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payPlus 1 _ _ _ q8 q15
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q67 q22 q8 q62) q85) q112 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q114) :); have q116 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q78
       (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le q5 _ q5 _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ q4))
       (@J_le X A l j)) :); have q122 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q118 q121 q116 :); have q143 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q142 q44 q50 :);
       have q144 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q123 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q6) q113 q143 :); have q145 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q22 q117 _ q19 q111) q23 q144 :); have q146 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q122 q145 :); have q147 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q115 q146 :);
       have q148 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q109 q147 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q148 :)
     exact Classical.byContradiction q149)

end SAV.MX.DynData
