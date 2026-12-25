-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.ShaAV.Bridge.Catalog
public import OAI.NumberTheory.ShaAV.MX.Theory
import OAI.NumberTheory.ShaAV.Bridge.Stage
import Mathlib.Analysis.Complex.IsIntegral
import OAI.NumberTheory.RankCircuits.Place.Weak

/-!
# Period exclusion

Adapted from `ShaFiniteness.Spec.Main`. This is the junction of point
approximation, transfer matrices, and arena impossibility.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits Filter

variable {X : AV} {F : Amb} {d : X.Defined F}

private def marking [TorusKit] {u : ParamV} (dim : u.dim = X.g) : Mark X u := by
  unfold Mark ParamV.Γ
  rw [dim]
  exact (X.torsionEquiv _ u.D_pos).symm

/-- Hardness of nonzero multiples, with allowance for the reduction in period. -/
def HardScaled (T : Twist (X.auto d)) (M : ℕ) : Prop :=
  ∀ a : ℤ, a ≠ 0 → (T.scale a).Hard (M / (a.natAbs : ℝ))

set_option maxHeartbeats 4000000 in
private lemma Timing.input {S u p M} (s : Timing S u p M) {T : Twist (X.auto d)}
    (hard : HardScaled T M) (k : T.Killed M) (i : Requests u) :
    Approx.Input S u p M (T.scale (scale i)) where
  clean := s.clean
  low := s.low
  high := s.high
  ple := s.ple
  logM := s.hi
  killed := k.scale _
  hard := by
    (set_option backward.isDefEq.respectTransparency false in
     let q5 := Real.log (ParamV.P u)
     let q6 := ParamV.P u ^ 101
     let q7 := Real.log q6
     let q8 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q7
     let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log 1) + q8
     let q10 : ℝ := Nat.cast (ParamV.d u)
     let q11 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q10
     let q12 := Real.log q11
     let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q12
     let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q13
     let q15 := Real.log q10
     let q16 := Real.log (ParamV.P u ^ 100)
     let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 101 q15 + OAI.NumberTheory.HeckeWeil.Money.scale 101 q16
     let q18 := q14 + q17
     let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 10100 q5
     let q20 := q19 + q9
     have q21 := OAI.NumberTheory.HeckeWeil.Money.payScale 100 101 (OAI.NumberTheory.HeckeWeil.Money.scale 0 q5 + q9 + q18) (q20 + q18) q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10100 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10100 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10100 _)))
     have q22 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q7
     have q23 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log 1)) _ q22
     have q24 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q5) _ q23
     have q25 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q24
     have q26 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 101
     have q27 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q21 q25 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q26)
     let q28 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q7
     let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log 1) + q28
     let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q5 + q29
     have q31 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q30 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 101 _ q17 q14 q16 (@OAI.NumberTheory.HeckeWeil.Money.payRight 101 _ _ _ q16
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 101 q16)))
     let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 101 q15 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q16
     let q33 := q14 + q32
     let q34 := q19 + q29
     have q35 := OAI.NumberTheory.HeckeWeil.Money.payScale 101 100 (q30 + q33) (q34 + q33) q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10100 q30 _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10100 _ q19 q29 q5
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10100 q5)))
     have q36 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 100
     have q37 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q36
     have q38 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q31 q35 q37
     have q39 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q27 q38
     have q40 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q33 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 99 _ q29 q19 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 99 _ _ q28 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 99 _)))
     have q41 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ Real.log_one
     have q42 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q40 (@OAI.NumberTheory.HeckeWeil.Money.payZero 99 _) q41
     let q43 := q19 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1) + q28)
     have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q14 q32 q12 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q13 _ q12
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q12)))
     have q45 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q46 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q12
     have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q46 _ q45
     have q48 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q32 _ q47
     have q49 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ q48
     have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 101 100 q15
     have q51 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q16) _ q50
     have q52 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q46) _ q51
     have q53 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ q52
     have q54 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q49 q53
     let q56 : ℝ := Int.cast (scale i)
     let q57 := |q56|
     let q58 := q57⁻¹
     let q59 := Real.log (q58 * Nat.cast M)
     let q60 := Real.log (Real.exp q6)
     let q62 := Real.log q58
     let q63 := Real.log (Nat.cast M)
     let q64 := q62 + q63
     let q66 := Real.log q57
     let q67 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q10
     let q68 := Real.log q67
     let q73 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q6
     let q75 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q73
     let q76 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q6
     let q79 := -q66
     let q81 := q76 + q75
     let q82 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q63
     let q83 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q11
     let q84 := q83 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1)
     let q85 := q82 + q84
     let q86 := q81 + q85
     have q87 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q62) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q66)
     let q88 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q59
     let q89 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q68
     have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q88 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q60 + q89)) _ q87
     have q91 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q86 _ q90
     have q92 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q91
     have q93 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q66) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q62)
     have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q88 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q60 + q89)) _ q93
     have q95 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q86 _ q94
     let q97 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q62 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q66
     have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q97 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q88 q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q89 q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q60)))
     have q99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q86 _ q98
     let q100 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q60
     let q101 := q97 + (q88 + (q100 + q89))
     have q102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q81 _ q85 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q76 _ q75 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q6)))
     have q106 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q81 _ q85 q73 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q75 _ q76 q73
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q73)))
     let q107 := q76 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q73
     have q108 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 (q86 + q101) (q107 + q85 + q101) q73 q106
     have q110 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q84 _ q82 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q83 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
     have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ q110
     have q113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q97 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q88 q68 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ q89 q100 q68
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q68)))
     let q114 := q83 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log 1)
     have q115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q107 + (q82 + q114)) _ q113
     have q116 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q114 _ q82 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q83 _ _ q11
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q11)))
     let q117 := q100 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q68
     let q118 := q88 + q117
     let q119 := q97 + q118
     have q120 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q119 _ q116
     let q126 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q11
     have q127 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q126 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log 1)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q63)
     have q128 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ q127
     have q129 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q119 _ q128
     have q130 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ q119 _ q62 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q97 q118 q62 q93)) q129
     let q131 := q107 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q63 + (q126 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log 1)))
     have q132 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q62 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q66) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q88 _ q117 q59
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q59))
     have q133 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q132
     let q135 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q62 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q66 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q59 + q117)
     have q136 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q63 + (q126 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q75 _ q76 q73
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q73))
     have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q135 _ q136
     have q138 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q126 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log 1)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q63)
     have q139 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q81 _ q138
     have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q135 _ q139
     have q142 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log 1)
     have q143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q126 _ q142
     let q144 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q63
     have q145 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q144 _ q143
     have q146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q81 _ q145
     have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q135 _ q146
     have q148 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q126 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q63)
     have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q81 _ q148
     have q150 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q135 _ q149
     let q154 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q62 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q66
     have q155 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q59) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ q89 q100 q68 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q68))
     have q156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ q155
     let q157 := q81 + (q82 + (q126 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1)))
     have q158 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q157 _ q156
     have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q100 + q89) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q59)
     have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ q160
     have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q157 _ q161
     have q163 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q88 q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q100 _ q89 q60
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q60)))
     have q164 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q157 _ q163
     have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q81 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q84 _ q82 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q83 q126 _ q11
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q11)))
     let q167 := q154 + (q88 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q60 + q89))
     have q168 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q167 _ q166
     have q176 := fun (q55 : q59 < q60) (q61 : q59 = q64) (q65 : q66 < q68) (q69 : Real.log 1 ≤ q63) (q70 : q68 = q11) (q71 : Real.log 1 = 0) (q72 : q73 ≤ q63) (q74 : q75 = q76) (q77 : q60 = q6) (q78 : q62 = q79) =>
       have q96 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q92 q95 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q78) :); have q103 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q77 :);
       have q104 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q99 q102 q103 :); have q105 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q96 q104 :); have q109 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ q6 q102) q108 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q74) :); have q112 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q111 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q71) :); have q121 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q70 :);
       have q122 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q115 q120 q121 :); have q123 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q112 q122 :); have q124 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q109 q123 :);
       have q125 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q105 q124 :); have q134 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q130 q133 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q61) :);
       have q141 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q137 q140 q72 :); have q151 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q147 q150 q69 :);
       have q152 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q141 q151 :); have q153 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q134 q152 :); have q159 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ q135 _ q66 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q66 q87)) q158 q65 :); have q165 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q162 q164 q55 :); have q174 := (fun
       (q80 : q11 ≤ 0) => have q169 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q168 (@OAI.NumberTheory.HeckeWeil.Money.payZero 2 _) q80 :); have q170 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q165 q169 :);
       have q171 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q159 q170 :); have q172 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q153 q171 :); have q173 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q125 q172 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q173 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q174 :)
     have q177 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q56
     have q178 := OAI.NumberTheory.HeckeWeil.Money.Translate.znat 0
     have q179 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q178 OAI.NumberTheory.HeckeWeil.Money.Translate.nzero
     have q180 := OAI.NumberTheory.HeckeWeil.Money.Translate.z_eq _ _ _ _ q177 q179
     have q181 := OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q180 (@And.left _ _ (@scale_bounds u i))
     have q184 := OAI.NumberTheory.HeckeWeil.Money.Translate.zWhole _ _ q177
     have q189 := fun (q182 : -1 < q56) => have q187 := (fun (q183 : q56 < 0) => have q185 := (OAI.NumberTheory.HeckeWeil.Money.Translate.unitN _ q184 q183 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q182 q185 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q187 :)
     have q223 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 101 q15
     have q224 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q16) _ q223
     have q225 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q46) _ q224
     have q226 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ q225
     have q227 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 101 q16
     have q228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q15) _ q227
     have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q46) _ q228
     have q230 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ q229
     let q233 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q46
     let q234 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q15 + OAI.NumberTheory.HeckeWeil.Money.scale 101 q16
     let q235 := q233 + q234
     have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 100 (Real.log 1)
     have q237 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q28 _ q236
     have q238 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q19 _ q237
     have q239 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q235 _ q238
     have q242 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q235 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q29 _ q19 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q28 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 1 _)))
     have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 1 q15
     have q244 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 101 q16) _ q243
     have q245 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q233 _ q244
     have q246 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ q245
     have q247 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q10
     have q248 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q10
     have q249 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ q248
     have q253 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q12
     have q254 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q253
     have q255 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q254
     have q256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ q255
     have q257 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q11
     have q258 := OAI.NumberTheory.HeckeWeil.Money.DB.oddSame (ParamV.P u) 50
     have q266 := fun (q259 : (0 < ParamV.P u ^ 100 :)) (q260 : ParamV.P u ≤ 0) => have q264 := (fun (q261 : 0 ≤ ParamV.P u) => have q262 := (OAI.NumberTheory.HeckeWeil.Money.DB.powZero _ 99 q261 q260 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q262 q259 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q264 :)
     have q274 := fun (q268 : q6 ≤ 0) => have q272 := (fun (q269 : 0 < ParamV.P u) => have q270 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q258 q269 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q270 q268 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q272 :)
     have q277 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q6
     have q282 := fun (q275 : q73 ≤ 0) => have q280 := (fun (q276 : 0 < q6) => have q278 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q277 q276 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q278 q275 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q280 :)
     have q300 := fun (q190 : -q56 ≤ q57 → OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 → q56 ≤ -1 → 0 < q57)
       (q191 : q56 ≤ -1 → q57 + 1 ≤ q67 → OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 → OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → 0 ≤ q10 → -q56 ≤ q57 → 0 < q10) (q192 : q62 = q79 → q60 = q6 → q75 = q76 → q68 = q11 → q59 = q64 → q73 ≤ q63 → q66 < q68 → q59 < q60 → q63 ≤ q83)
       (q193 : Real.log 1 ≤ q15 → q63 ≤ q83 → q12 = Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q15 → Real.log (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1 → q15 ≤ q16 → Real.log 1 = 0 → q73 ≤ q63 → q16 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q5 → q7 = OAI.NumberTheory.HeckeWeil.Money.scale 101 q5 → q73 ≤ 0)
       (q194 : q62 = q79 → q60 = q6 → Real.log 1 = 0 → q68 = q11 → q59 = q64 → q66 < q68 → q59 < q60 → Real.log 1 ≤ q63 → -q6 ≤ q11) (q195 : Real.log 1 ≤ q63) (q196 : Real.log (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q197 : 0 < Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (q198 : q68 = q11) (q199 : (q10 ≤ ParamV.P u ^ 100 :)) (q200 : q57 + 1 ≤ q67)
       (q201 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
       (q202 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q203 : Real.log 1 = 0) (q204 : q57 < q67) (q205 : 0 ≤ q10)
       (q206 : @LT.lt ℝ _ 0 (Nat.cast M)) (q207 : q73 ≤ q63) (q208 : q58 * Nat.cast M < Real.exp q6) (q209 : q16 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q5) (q210 : q75 = q76) (q211 : q60 = q6)
       (q212 : q7 = OAI.NumberTheory.HeckeWeil.Money.scale 101 q5) (q213 : q62 = q79) (q214 : -q56 ≤ q57) (q215 : @LT.lt ℝ _ 0 1) => have q240 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ q43 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ _ q47)) q239 q196 :); have q298 := (fun (q216 : q56 ≤ -1) =>
       have q217 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q197 (q191 q216 q200 q201 q202 q205 q214) :); have q218 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q217 :);
       have q219 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q218 :); have q220 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q44 q54 q219 :); have q221 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 99 _ _ _ _ _ q40 (@OAI.NumberTheory.HeckeWeil.Money.payZero 99 _) (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q203)) q220 :); have q222 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 100 _ _ _ _ q7 q21 q25 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q7 _ q212)) (@OAI.NumberTheory.HeckeWeil.Money.payLe 101 _ _ _ q16 _ q31 q35
       (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q16 _ q209))) q221 :); have q231 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (q191 q216 q200 q201 q202 q205 q214) q199 :);
       have q232 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q226 q230 q231 :); have q241 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q232 q240 :); have q250 := (OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q249
       (q191 q216 q200 q201 q202 q205 q214) :); have q251 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ q247 q215 q250 :);
       have q252 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q242 q246 q251 :); have q267 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (q191 q216 q200 q201 q202 q205 q214) q199 :);
       have q283 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q57) (q190 q214 q202 q201 q216) :); have q284 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q283 q206 :);
       have q285 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q284 :); have q286 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ (q190 q214 q202 q201 q216) q204 :);
       have q287 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q284 q208 :); have q288 := (q193 q251 (q192 q213 q211 q210 q198 q285 q207 q286 q287) q218 q196 q231 q203 q207 q209 q212 :);
       have q289 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q282 q288 :); have q290 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q274 q289 :); have q291 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q266 q267 q290 :);
       have q292 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.neg q258 q291 :); have q293 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.left q6) _ _ _ q257 q292
       (q194 q213 q211 q203 q198 q285 q286 q287 q195) :); have q294 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q20 q34 _ q7
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q9 q29 q19 q7 q23)) q256 q293 :); have q295 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q252 q294 :); have q296 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q241 q295 :);
       have q297 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q222 q296 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q297 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q298 :)
     have q306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q56)
     have q307 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q57 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q306
     have q308 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q307
     let q310 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q56
     let q311 := OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q310
     let q312 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q57
     let q313 := q312 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q314 := q311 + q313
     have q315 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q314 (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q310 + q313) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 6931 _)))
     have q316 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q314 (q311 + (q312 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q313 _ q311 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q312 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
     let q319 := OAI.NumberTheory.HeckeWeil.Money.scale 6933 1 + q310
     have q320 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q314 (q319 + q313) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q311 _ q313 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q310 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 6932 _)))
     have q322 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6932 1 1
     have q323 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q56) _ q322
     have q324 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q313 _ q323
     have q325 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q324
     have q327 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q57)
     have q328 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q56) _ q327
     have q329 := OAI.NumberTheory.HeckeWeil.Money.payZero 1
       (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q56 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q57 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
     have q336 := fun (q301 : -q56 ≤ q57) (q302 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       (q303 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q304 : q56 ≤ -1) =>
       have q309 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q308 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q57 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q57
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q57))) q301 :); have q317 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q315 q316 q302 :); have q318 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q309 q317 :);
       have q321 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q316 q320 q303 :); have q326 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q319 q313 q56
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q310 _ q56 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q56))) q325 q304 :); have q334 := (fun (q305 : q57 ≤ 0) =>
       have q330 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q328 q329 q305 :); have q331 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q326 q330 :); have q332 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q321 q331 :);
       have q333 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q318 q332 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q333 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q334 :)
     have q337 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q336
     have q345 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6933 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q56)
     have q346 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q57 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q67 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q345
     have q347 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q346
     have q348 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q67 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _
       (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q57)
     have q349 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q319 _ q348
     let q351 := OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + q310
     let q352 := q312 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q67 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q353 := q351 + q352
     have q354 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q353 (q319 + q352) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q319 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q310 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 6931 _)))
     have q355 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q356 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q67) _ q355
     have q357 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q312 _ q356
     have q358 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q351 _ q357
     have q359 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q353 (q351 + (q312 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q67 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q358
     have q361 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q353 (OAI.NumberTheory.HeckeWeil.Money.scale 6934 1 + q310 + q352) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q351 _ q352 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q310 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 6932 _)))
     have q365 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q349 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q319 _ q352 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q310 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6933 1 _)))
     have q366 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q67)
     have q367 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q57) _ q366
     have q368 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q319 _ q367
     have q375 := fun (q338 : q56 ≤ -1) (q339 : q57 + 1 ≤ q67) (q340 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
       (q341 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q342 : 0 ≤ q10) (q343 : -q56 ≤ q57) =>
       have q350 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q347 q349 q343 :); have q360 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q354 q359 q341 :);
       have q362 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q359 q361 q340 :); have q363 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q360 q362 :); have q364 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q350 q363 :);
       have q369 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q365 q368 q339 :); have q373 := (fun (q344 : q10 ≤ 0) => have q370 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q56 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q319 _ q56 q345) (@OAI.NumberTheory.HeckeWeil.Money.payNeg 1 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ q323)) q338) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q67 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q67 q367)
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ q323) (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q67 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.rpZero _ q10 q342 q344))) :);
       have q371 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q369 q370 :); have q372 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q364 q371 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q372 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q373 :)
     have q376 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q375
     have q386 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q75 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q6)
     let q387 := q82 + q83
     have q388 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q387 _ q386
     have q389 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ q388
     have q393 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q387 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q75 _ q76 q73 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q73))
     have q394 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ q393
     let q395 := q81 + q387
     have q396 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 (q395 + q101) (q107 + q387 + q101) q73 q394
     have q398 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q119 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q387 _ q107 q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q83 q126 q82 q11
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q11)))
     have q403 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ q119 _ q62 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q97 q118 q62 q93))
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q119 q63 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q107 q63 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q82 q126 q63 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q63))))
     have q405 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q63 + q126) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q75 _ q76 q73 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q73))
     have q406 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q135 _ q405
     have q409 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q167 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q81 q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q83 q126 q144 q11
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q11)))
     let q410 := q81 + (q144 + q126)
     have q411 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q81 + (q144 + q83) + q167) (q410 + q167) q11 q409
     have q419 := fun (q377 : q62 = q79) (q378 : q60 = q6) (q379 : q75 = q76) (q380 : q68 = q11) (q381 : q59 = q64) (q382 : q73 ≤ q63) (q383 : q66 < q68) (q384 : q59 < q60) =>
       have q390 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q378 :); have q391 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q101 _ _ q60 q98) q389 q390 :);
       have q392 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 2 _ _ _ q79 q62 (@OAI.NumberTheory.HeckeWeil.Money.payNeg 2 _ _ q66 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q167 _ _ q66 q90))
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q62 q94) (@OAI.NumberTheory.HeckeWeil.Money.flipEq q62 q79 q377)) q391 :); have q397 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ q6 q389) q396 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q379) :); have q399 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q380 :);
       have q400 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q119 q101 _ q68 q113) q398 q399 :); have q401 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q397 q400 :);
       have q402 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q392 q401 :); have q404 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q403 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ q135 _ q59 q132)
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q381) :); have q407 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q406 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q135 q63
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q81 q63 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q144 q126 q63 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q63)))) q382 :);
       have q408 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q404 q407 :); have q417 := (fun (q385 : q83 < q63) => have q412 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q411
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q395 q167 q63 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q387 q81 q63 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q144 q82 q83 q63
       (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q63)))) q385 :); have q413 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 1 _ _ _ q59 q60
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q59 q161) (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ q167 _ q60 q163) q384) q412 :); have q414 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLt 1 _ _ _ q66 q68 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ q135 _ q66 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q154 _ _ q66 q87))
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q68 q156) q383) q413 :); have q415 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q408 q414 :); have q416 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q402 q415 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q416 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q417 :)
     have q420 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q419
     let q431 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log q63) + OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q432 := q431 + (q13 + q17)
     have q433 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10100 q5
     have q434 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q433
     let q435 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log q73)
     let q436 := q8 + q435
     let q437 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log 1) + q436
     have q438 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q437 _ q434
     have q439 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q432 _ q438
     let q440 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q5 + OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q441 := q19 + OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q442 := q441 + q437
     have q443 := OAI.NumberTheory.HeckeWeil.Money.payScale 100 101 (q440 + q437 + q432) (q442 + q432) q5 q439
     have q444 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q432 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q437 _ q440 q7 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q436 _ _ q7
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q8 q28 q435 q7 q22)))
     let q446 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log 1) + (q28 + q435)
     let q447 := q440 + q446
     have q448 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q447 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 101 _ _ q431 q16 (@OAI.NumberTheory.HeckeWeil.Money.payRight 101 q32 q17 q13 q16
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 101 _ _ _ q16 q227)))
     let q452 := q431 + (q13 + q32)
     have q453 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q452 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 99 _ q446 q441 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 99 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 99 _)))
     have q456 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q457 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q19 _ q456
     have q458 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1) + q436) _ q457
     have q459 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q452 _ q458
     have q460 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q435 _ q22
     have q461 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1)) _ q460
     have q462 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q441 _ q461
     have q463 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q452 _ q462
     have q464 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q459 q463
     let q465 := q19 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q466 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q435 _ q8 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 _))
     have q467 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q465 _ q466
     have q468 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q452 _ q467
     let q470 := q465 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1) + (q8 + OAI.NumberTheory.HeckeWeil.Money.scale 200 (Real.log q73)))
     have q471 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log q63)) _ q45
     have q472 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q46 + q32) _ q471
     have q473 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q470 _ q472
     let q474 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log q63) + OAI.NumberTheory.HeckeWeil.Money.scale 200 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q475 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q474 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q32 _ q46 q15 q51)
     have q476 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q470 _ q475
     have q477 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q473 q476
     let q483 := q465 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1) + q436)
     have q484 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 (Real.log q63)
     have q485 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q484
     let q486 := q46 + q234
     have q487 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q486 _ q485
     have q488 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q483 _ q487
     have q492 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 (Real.log q63)) _ q45
     have q493 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q486 _ q492
     have q494 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q483 _ q493
     have q495 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 (Real.log q63) + OAI.NumberTheory.HeckeWeil.Money.scale 100 (Real.log (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q486) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ q465 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q436 _ q236))
     let q497 := OAI.NumberTheory.HeckeWeil.Money.scale 101 (Real.log 1) + q436
     let q498 := q465 + q497
     let q499 := q431 + q486
     let q500 := q441 + q497
     have q501 := OAI.NumberTheory.HeckeWeil.Money.payScale 100 1 (q498 + q499) (q500 + q499) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q465 q441 _ _ q457))
     have q502 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q500 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q486 _ q431 q12 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q46 q13 q234 q12 q253))
     have q503 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q501 q502
     have q505 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 1 (Real.log 1)
     have q506 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q436 _ q505
     have q507 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q441 _ q506
     have q508 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q431 + (q13 + q234)) _ q507
     have q516 := fun (q421 : Real.log 1 ≤ q15) (q422 : q63 ≤ q83) (q423 : q12 = Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q15) (q424 : Real.log (Real.log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < Real.log 1) (q425 : q15 ≤ q16) (q426 : Real.log 1 = 0) (q427 : q73 ≤ q63) (q428 : q16 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q5)
       (q429 : q7 = OAI.NumberTheory.HeckeWeil.Money.scale 101 q5) => have q445 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q443 q444 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q429) :);
       have q449 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q428 :); have q450 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q448 (@OAI.NumberTheory.HeckeWeil.Money.payScale 101 100 _ _ q5
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10100 q447 _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10100 q440 q441 q446 q5 q434))) q449 :); have q451 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q445 q450 :);
       have q454 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q426 :); have q455 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q453 (@OAI.NumberTheory.HeckeWeil.Money.payZero 99 _) q454 :);
       have q478 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q452 _ q12 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ q431 q12
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q46 q13 q32 q12 q253))) q477 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q12 _ q423) :); have q482 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 101 _ _ q470 q15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 101 _ _ q474 q15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 101 _ _ q46 q15 q224)))
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 101 _ _ q470 q16 (@OAI.NumberTheory.HeckeWeil.Money.payRight 101 _ _ q474 q16 (@OAI.NumberTheory.HeckeWeil.Money.payRight 101 _ q234 q46 q16 q228))) q425 :);
       have q496 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q494 q495 q424 :); have q509 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q508 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q432 q442 q15
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q431 q15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q234 q17 q13 q15 q244))) q421 :); have q514 := (fun (q430 : 0 < q73) =>
       have q469 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q464 q468 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ q6 q430)) :);
       have q479 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q469 q478 :); have q480 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q455 q479 :); have q481 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q451 q480 :);
       have q489 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q430 q427 :); have q490 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q470 _ _ q467) q488 q489 :);
       have q491 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q482 q490 :); have q504 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q431 _ q486 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ _ q484))) q503 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q63 _
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q63) _ q83 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q11 q12 q257 1) (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ q73 q63 q430 q427) q422) :);
       have q510 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q504 q509 :); have q511 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q496 q510 :); have q512 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q491 q511 :);
       have q513 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q481 q512 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q513 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q514 :)
     have q517 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q516
     let q527 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q11
     let q528 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q6 + q144 + (q527 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1))
     have q529 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q62) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q66)
     let q530 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q59
     let q531 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q68
     have q532 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q530 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q60 + q531)) _ q529
     have q533 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q528 _ q532
     have q534 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q533
     have q535 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q66) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q62)
     have q536 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q530 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q60 + q531)) _ q535
     have q537 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q528 _ q536
     have q539 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q530 q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q100 _ q531 q60
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q60)))
     have q540 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q528 _ q539
     let q541 := q154 + (q530 + (q100 + q531))
     have q542 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q144 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)
     have q543 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q527 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1)) _ q542
     have q544 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q541 _ q543
     let q548 := q76 + q144
     have q549 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q548 + (q527 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1)) + q541)
     have q550 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q541 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q548 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q527 _ q142))
     have q552 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q117 _ q530 q68 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q531 q100 q68
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q68)))
     have q553 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q548 + (q527 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log 1))) _ q552
     let q554 := q154 + (q530 + q117)
     have q555 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q554 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q114 q548 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q527 q83 _ q11
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q11)))
     have q560 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q554 _ q62 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q154 _ q62 q535))
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q554 q63 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q548 q114 q63 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q144 q76 q63 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q63))))
     let q561 := q76 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q63 + q114
     have q562 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q59)
     have q563 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q62 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q66) _ q562
     have q564 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q561 _ q563
     let q566 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q62 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q66
     have q567 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q566 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q117 _ q88 q68 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q531 q100 q68
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q68)))
     have q568 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q561 _ q567
     have q571 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q566 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q530 q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q100 _ q531 q60
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q60)))
     have q572 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q561 _ q571
     let q574 := q566 + (q530 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q60 + q531))
     have q575 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q83 _ q142
     have q576 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q76 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q63) _ q575
     have q577 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q574 _ q576
     have q578 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q574 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q548 q84 q63 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q144 q76 q63
       (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q63)))
     have q580 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q574 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q84 q548 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q527 q83 _ q11
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q11)))
     have q588 := fun (q518 : q62 = q79) (q519 : q60 = q6) (q520 : Real.log 1 = 0) (q521 : q68 = q11) (q522 : q59 = q64) (q523 : q66 < q68) (q524 : q59 < q60) (q525 : Real.log 1 ≤ q63) =>
       have q538 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q534 q537 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q518) :); have q545 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q519 :);
       have q546 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q540 q544 q545 :); have q547 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q538 q546 :); have q551 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q549 q550
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q520) :); have q556 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q521 :); have q557 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q553 q555 q556 :);
       have q558 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q551 q557 :); have q559 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q547 q558 :); have q565 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q560 q564
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q522) :); have q569 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q561 q66
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q118 q66 q529)) q568 q523 :); have q570 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q565 q569 :); have q573 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q561 q59 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q566 q59 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q530 q88 _ q59
       (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q59)))) q572 q524 :); have q579 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q577 q578 q525 :); have q586 := (fun (q526 : q11 < -q6) =>
       have q581 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q580 (@OAI.NumberTheory.HeckeWeil.Money.payNeg 1 _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q528 _ q574 q6 q543)) q526 :);
       have q582 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q579 q581 :); have q583 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q573 q582 :); have q584 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q570 q583 :);
       have q585 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q559 q584 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q585 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q586 :)
     have q589 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q588
     have q590 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Nat.cast M)
     have q591 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast M)
     have q592 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ q591
     have q593 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_lt _ _ _ _ OAI.NumberTheory.HeckeWeil.Money.Translate.nzero q591
     have q594 := Nat.Prime.pos (@Subtype.property ℕ (fun p => Nat.Prime p) p)
     have q595 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q593 (LT.lt.trans_le q594 (ple s))
     have q596 := OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q592 q595
     have q597 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ q590 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q596
     have q598 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q608 := fun (q599 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q600 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q602 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q599 :);
       have q603 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q600 :); have q606 := (fun (q601 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q604 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q603
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _))
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q601) :); have q605 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q602 q604 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q605 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q606 :)
     have q609 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q608 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q619 := fun (q610 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q611 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
       (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q613 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) q610 :);
       have q614 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) q611 :); have q617 := (fun (q612 : 1 ≤ Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q615 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q614
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) q612) :); have q616 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q613 q615 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q616 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q617 :)
     have q620 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q619 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q621 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q598 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) q609 q620
     have q622 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q10 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q623 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
     have q624 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q622 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q623)
     have q625 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 100
     have q626 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
     have q627 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
     have q628 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q626 q627
     have q629 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 99
     have q630 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q628 q629
     have q631 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q625 q630
     have q632 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q248 q631
     have q633 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q632 (ParamV.d_real u)
     have q634 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q633
     have q635 := OAI.NumberTheory.HeckeWeil.Money.Translate.zabs (scale i)
     have q636 := OAI.NumberTheory.HeckeWeil.Money.Translate.zpow 2 (ParamV.d u)
     have q637 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (Int.cast 2) (ParamV.d u)
     have q638 := OAI.NumberTheory.HeckeWeil.Money.Translate.znat 2
     have q639 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
     have q640 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q638 q639
     have q641 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q640 q248
     have q642 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q637 q641
     have q643 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q636 q642
     have q644 := OAI.NumberTheory.HeckeWeil.Money.Translate.z_gap _ _ _ _ q635 q643 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.z_lt _ _ q57 q67 q635 q643) (@And.right _ _
       (@scale_bounds u i)))
     have q645 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q248
     have q646 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 101
     have q647 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 100
     have q648 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q626 q647
     have q649 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 100
     have q650 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q648 q649
     have q651 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q646 q650
     have q652 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q639 q651
     have q653 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q63
     have q654 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q652 q653
     have q655 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q654 (lo s)
     have q656 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q651
     have q657 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast M) (Nat.cast (Int.natAbs (scale i)))
     have q658 := OAI.NumberTheory.HeckeWeil.Money.Translate.nabs (scale i)
     have q659 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q658
     have q660 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q591 q659
     have q661 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast M) q58
     have q662 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q660 q661
     have q663 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q657 q662
     have q664 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q656 q663
     have q667 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 1 0 q6
     have q690 := fun (q683 : 0 < q11) (q684 : 0 ≤ Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q688 := (fun (q685 : q10 ≤ 0) => have q686 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q684 q685 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q686 q683 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q688 :)
     let q693 := q19 + (OAI.NumberTheory.HeckeWeil.Money.scale 101 (Real.log 1) + q28)
     have q694 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q693 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 101 _ _ q233 q15 q224)
     have q695 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q693 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 101 _ q234 q233 q16 q228)
     have q705 := fun (q699 : q73 ≤ 0) => have q703 := (fun (q700 : 0 < q6) => have q701 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q277 q700 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q701 q699 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q703 :)
     let q720 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q62 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q66 + q118
     have q721 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q720 _ q576
     have q722 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q720 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q548 q84 q63 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q144 q76 q63
       (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q63)))
     let q725 := q548 + q84
     have q726 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q100 + q531) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q59)
     have q727 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q566 _ q726
     have q728 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q725 _ q727
     have q729 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q725 _ q571
     have q737 := fun (q710 : q62 = q79) (q711 : q60 = q6) (q712 : Real.log 1 = 0) (q713 : q68 = q11) (q714 : q59 = q64) (q715 : Real.log 1 ≤ q63) (q716 : q66 < q68) (q717 : q59 < q60) =>
       have q719 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q79 q62 q534 q537 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q62 q79 q710))
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q60 q6 q540 q544 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q60 q6 q711))) (@OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ _ q549 q550 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q712)) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q68 q11 q553 q555
       (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q68 q11 q713))) :); have q723 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q721 q722 q715 :); have q724 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q64 q59 q560 q564 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q59 q64 q714)) q723 :); have q730 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q728 q729 q717 :);
       have q735 := (fun (q718 : q11 < -q6) => have q731 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q730 (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q11 _ q580 (@OAI.NumberTheory.HeckeWeil.Money.payNeg 1 _ _ q6
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q528 _ q574 q6 q543)) q718) :); have q732 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q66 q68
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q720 _ q66 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q566 _ q118 q66 q529)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q68 q567) q716) q731 :);
       have q733 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q724 q732 :); have q734 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q719 q733 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q734 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q735 :)
     have q744 := fun (q4 : (¬Real.exp (ParamV.P u ^ 101) ≤ Nat.cast M / Nat.cast (Int.natAbs (scale i)) :)) => have q665 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q664 q4 :);
       have q666 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q665 :);
       have q668 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q300 q337 q376 q420 q517 q589 q597 q621 q609 q624 q634 q644 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower Real.log_one
       (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.z_lt _ _ q57 q67 q635 q643) (@And.right _ _ (@scale_bounds u i))) q645 q595 q655 q666 q36 q667 (Real.log_exp q6) q26 (Real.log_inv q57)
       (OAI.NumberTheory.HeckeWeil.Money.DB.absB q56) OAI.NumberTheory.HeckeWeil.Money.DB.onePos :); have q669 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q189 q668 :);
       have q670 := (OAI.NumberTheory.HeckeWeil.Money.Translate.ne_gt _ _ q181 q669 :); have q671 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q670 (OAI.NumberTheory.HeckeWeil.Money.DB.absA q56) :);
       have q672 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q57) q671 :); have q673 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q672 q595 :);
       have q674 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q673 q666 :); have q675 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q673 :); have q676 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q671
       (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.z_lt _ _ q57 q67 q635 q643) (@And.right _ _ (@scale_bounds u i))) :);
       have q677 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q176 q674 q675 q676 q597 q624 Real.log_one q655 q667 (Real.log_exp q6) (Real.log_inv q57) :); have q678 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q677 :);
       have q679 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q678 :); have q680 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q44 q54 q679 :); have q681 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q42 q680 :);
       have q682 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q39 q681 :); have q691 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q690 q677 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q609) :);
       have q692 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q691 q634 :); have q696 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q694 q695 q692 :); have q697 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ q43 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q233 _ _ _ q47))
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q43 _ _ _ q238) q621) q696 :); have q698 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q691 q634 :); have q706 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q705
       (@OAI.NumberTheory.HeckeWeil.Money.protectCut _ q516 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ q10 q15 q247 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
       (@OAI.NumberTheory.HeckeWeil.Money.Translate.unitP q10 q249 q691)) (@OAI.NumberTheory.HeckeWeil.Money.protectCut _ q419 (Real.log_inv q57) (Real.log_exp q6) q667 q624 q675 q655 q676 q674) q678 q621 q692 Real.log_one q655 q36 q26) :);
       have q707 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q274 q706 :); have q708 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q266 q698 q707 :); have q709 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.neg q258 q708 :);
       have q738 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q737 (Real.log_inv q57) (Real.log_exp q6) Real.log_one q624 q675 q597 q676 q674 :); have q739 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.Bridge.left q6) _ _ _ q257 q709 q738 :); have q740 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q20 q34 _ q7
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q9 q29 q19 q7 q23)) q256 q739 :); have q741 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ q15 q242 q246
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ q10 q15 q247 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
       (@OAI.NumberTheory.HeckeWeil.Money.Translate.unitP q10 q249 q691))) q740 :); have q742 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q697 q741 :); have q743 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q682 q742 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q743 :)
     exact fun (q1 : X.pts) (q2 : Finset X.pts) (q3 : ∀ (g : ↥(fixer F)), (Twist.scale T (scale i)).act g q1 ∈ q2) => have q745 := (hard _ (@And.left _ _ (@scale_bounds u i)) _ _ q3 :); (le_trans (Classical.byContradiction q744) q745 :))

private lemma clean (X : AV) (F : Amb) [NumberField F] :
    ∀ᶠ q in cofinite, Good X F q := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have ne : ∀ᶠ q in cofinite, q ≠ p := by simp
  filter_upwards [ne, X.slack.cofinite, cofinite_unram F] with q h hs hu
  exact ⟨fun he => h (Subtype.ext he), hs, hu⟩

variable [TorusKit] [ArchTorusKit] [MetricKit]
  [Approximation] [MX.Theory] [ArenaTheory]
  [X.Standard] [X.Simple]

open IntermediateField in
lemma bounded [NumberField F] (d : X.Defined F) (facts : Facts X) :
    ∃ (L : Amb) (_ : NumberField L) (le : F ≤ L), ∀ᶠ M in atTop,
      ∀ T : Twist (X.auto (d.mono le)), T.Killed M → ¬HardScaled T M := by
  classical
  have : X.Algebraic := d.algebraic
  have pos : 0 < X.g := X.g_pos_iff.mpr AV.Simple.nontrivial
  have : NeZero X.g := ⟨pos.ne'⟩
  -- Enlarge the base field once and for all.
  obtain ⟨F₀, _, approx⟩ := Approximation.requests X
  have : NumberField ℚ⟮Complex.I⟯ :=
    numberField_adjoin (Set.finite_singleton _) (by
      rintro _ rfl; exact Complex.isIntegral_rat_I)
  let L := F ⊔ F₀ ⊔ ℚ⟮Complex.I⟯
  have imag : Complex.I ∈ L := adjoin_simple_le_iff.mp le_sup_right
  have le : F ≤ L := le_sup_left.trans le_sup_left
  refine ⟨L, inferInstance, le, ?_⟩
  have dl := d.mono le
  -- All thresholds independent of period.
  obtain ⟨S₀, ha⟩ := approx L (le_sup_right.trans le_sup_left) dl
  obtain ⟨S₁, hm⟩ := MX.Theory.kit X L dl
  obtain ⟨S₂, hg⟩ := out_finset (clean X L)
  obtain ⟨R, hn⟩ := ArenaTheory.limit
  let S := S₀ ∪ S₁ ∪ S₂
  have sub₀ : S₀ ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have sub₁ : S₁ ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have good : ∀ q ∉ S, Good X L q :=
    fun q h => hg q (fun hq => h (Finset.mem_union_right _ hq))
  have aux : ∀ᶠ u in largeV X.g,
      R ≤ u.L ∧ u.dim = X.g ∧ Module.finrank ℚ L ≤ u.Y ∧ Room S u :=
    (ParamV.tendsto_L.eventually (eventually_ge_atTop _)).and
      (ParamV.eventually_dim.and
        ((ParamV.tendsto_Y.eventually (eventually_ge_atTop _)).and (room S X.g)))
  filter_upwards [timing pos S ((ha S sub₀).and (hm.and aux))] with M h T k hard
  obtain ⟨u, ⟨request, kit, big, dim, many, hr⟩, p, s⟩ := h
  -- One catalog and arena: it has both the matrix kit and all switches.
  obtain ⟨C⟩ := catalog (marking dim) s k (good p s.clean).slack
    (fun i => request p M _ (s.input hard k i))
  obtain ⟨A, he, leL, cleanA, q, prepared⟩ := stage facts good imag dim many hr C
  have has := kit A he leL (fun q hq hq' => cleanA q hq (sub₁ hq'))
  exact hn A.u (he.symm ▸ big) A.K A.arena has q prepared

end SAV.Bridge
