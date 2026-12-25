-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.MX.Eval.Bounded
public import OAI.NumberTheory.ShaAV.MX.Eval.Affine

/-!
# Adding bounded arcs

Use a well-conditioned addition chart at the pair of residual points,
choosing peak indices also at the sum and difference. The comparison
with metric weights bounds the denominator of the chart from below,
so we can invert it after shrinking at the cost of a geometric slack.
-/

public section

namespace SAV.MX.PeakBound

open OAI.NumberTheory.RankCircuits EC

variable {X : AV} {σ : Type*} {t u : X.Arc σ} {w : World} {R K : ℝ}

local notation "pairIdx" => toLex (α := X.ι × X.ι)

private noncomputable def chart (t u : X.Arc σ) (i j k l : X.ι) : MvPowerSeries σ ℂ :=
  MvPolynomial.aeval ((t.pair u).aff (pairIdx (i,j))) (X.addPoly k l)

variable [X.Standard] {i j k l : X.ι}

private lemma chart_eq :
    chart t u i j k l = Ring.inverse (t.coord i * u.coord j)^2 *
      (t.para u * (t+u).coord k * (t-u).coord l) := by
  rw [chart, PV.Inf.aeval_aff, t.addPoly_eval, t.pair_coord]
  exact X.addPoly_homogeneous k l

private lemma chart_div (hk : X.coord (t+u).base k ≠ 0) (k' : X.ι) :
    (t+u).aff k k' * chart t u i j k l = chart t u i j k' l := by
  rw [chart_eq, chart_eq, ← (t+u).aff_mul_coord hk k']
  ring

variable [MetricKit] [X.Algebraic]

private lemma chart_lower
    (hi : X.Peak w t.base i) (hj : X.Peak w u.base j)
    (hk : X.Peak w (t+u).base k) (hl : X.Peak w (t-u).base l)
    (hK : Enough X w K) :
    (K^6)⁻¹ ≤ w.v (MvPowerSeries.constantCoeff (chart t u i j k l)) := by
  rw [PV.Inf.base_add] at hk
  rw [PV.Inf.base_sub] at hl
  rw [← Aug.res_series, chart_eq]
  simp only [map_mul, map_pow, Aug.res_inverse, PV.Inf.reduce, PV.Inf.res_para,
    PV.Inf.base_add, PV.Inf.base_sub]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := X.coord t.base i * X.coord u.base j
   let q3 := DFunLike.coe (World.v w) q2⁻¹
   let q4 := DFunLike.coe (World.v w) (AV.para X t.base u.base)
   let q5 := t.base + u.base
   let q6 := DFunLike.coe (World.v w) (X.coord q5 k)
   let q7 := t.base - u.base
   let q8 := DFunLike.coe (World.v w) (X.coord q7 l)
   let q9 : ℝ := Tropic.Op.inv Mist.kit (Tropic.Op.pow Mist.kit K 6)
   let q10 : ℝ := Tropic.Op.pow Mist.kit q3 2
   let q11 := Real.log q10
   let q12 := Real.log q4
   let q13 := Real.log q6
   let q14 : ℝ := Tropic.Op.add Mist.kit q12 q13
   let q15 : ℝ := Tropic.Op.mul Mist.kit q4 q6
   let q16 := Real.log q15
   let q17 : ℝ := Tropic.Op.sub Mist.kit q14 q16
   let q18 := Real.log q8
   let q19 : ℝ := Tropic.Op.add Mist.kit q16 q18
   let q20 : ℝ := Tropic.Op.mul Mist.kit q15 q8
   let q21 := Real.log q20
   let q22 : ℝ := Tropic.Op.sub Mist.kit q19 q21
   let q23 : ℝ := Tropic.Op.add Mist.kit q11 q21
   let q24 : ℝ := Tropic.Op.mul Mist.kit q10 q20
   let q25 := Real.log q24
   let q26 : ℝ := Tropic.Op.sub Mist.kit q23 q25
   let q27 : ℝ := Tropic.Op.sub Mist.kit (Real.log q9) q25
   let q28 := DFunLike.coe (World.v w) (X.coord t.base i)
   let q29 := Real.log q28
   let q30 := PV.size X.toPV w t.base
   let q31 := DFunLike.coe (World.v w) (X.coord u.base j)
   let q32 := Real.log q31
   let q33 := PV.size X.toPV w u.base
   let q34 := PV.size X.toPV w q5
   let q35 := Real.log q34
   let q36 := PV.size X.toPV w q7
   let q37 := Real.log q36
   let q38 := (AV.slack X).toFun w
   let q39 := Real.log q38
   let q40 := AV.weight X w t.base
   let q41 : ℝ := Tropic.Op.pow Mist.kit q40 2
   let q42 : ℝ := Tropic.Op.add Mist.kit q12 (Real.log q41)
   let q43 : ℝ := Tropic.Op.mul Mist.kit q4 q41
   let q44 := Real.log q43
   let q45 : ℝ := Tropic.Op.sub Mist.kit q42 q44
   let q46 := AV.weight X w u.base
   let q47 : ℝ := Tropic.Op.pow Mist.kit q46 2
   let q48 : ℝ := Tropic.Op.add Mist.kit q44 (Real.log q47)
   let q49 : ℝ := Tropic.Op.mul Mist.kit q43 q47
   let q50 := Real.log q49
   let q51 : ℝ := Tropic.Op.sub Mist.kit q48 q50
   let q52 := AV.weight X w q5
   let q53 := Real.log q52
   let q54 := AV.weight X w q7
   let q55 := Real.log q54
   let q56 : ℝ := Tropic.Op.add Mist.kit q53 q55
   let q57 : ℝ := Tropic.Op.mul Mist.kit q52 q54
   let q58 := Real.log q57
   let q59 : ℝ := Tropic.Op.add Mist.kit (Real.log q40) (Real.log q30)
   let q60 : ℝ := Tropic.Op.mul Mist.kit q40 q30
   let q61 := Real.log q60
   let q62 : ℝ := Tropic.Op.add Mist.kit (Real.log q46) (Real.log q33)
   let q63 : ℝ := Tropic.Op.mul Mist.kit q46 q33
   let q64 := Real.log q63
   let q65 : ℝ := Tropic.Op.sub Mist.kit q62 q64
   let q66 : ℝ := Tropic.Op.inv Mist.kit q38
   let q67 := Real.log q66
   let q68 : ℝ := Tropic.Op.add Mist.kit q53 q35
   let q69 : ℝ := Tropic.Op.mul Mist.kit q52 q34
   let q70 := Real.log q69
   let q71 : ℝ := Tropic.Op.sub Mist.kit q68 q70
   let q72 : ℝ := Tropic.Op.add Mist.kit q55 q37
   let q73 : ℝ := Tropic.Op.mul Mist.kit q54 q36
   let q74 := Real.log q73
   let q75 : ℝ := Tropic.Op.sub Mist.kit q72 q74
   let q76 := DFunLike.coe (World.v w) q2
   let q77 : ℝ := Tropic.Op.inv Mist.kit q76
   let q78 : ℝ := Tropic.Op.add Mist.kit q29 q32
   let q79 : ℝ := Tropic.Op.mul Mist.kit q28 q31
   let q80 := Real.log q79
   have q81 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                               (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                               (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                               (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                               (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                               (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                               (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 0 (Real.log (Tropic.Op.pow Mist.kit K 6)) 207 rfl rfl
   have q82 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                               (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                               (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                               (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                               (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                               (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                               (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 1 (Real.log K) 207 rfl rfl
   have q83 := Tropic.Lin.rscale _ _ _ _ q81 _ _ q82 _ _ (Mist.Rule.log_pow K 6)
   have q84 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 207 rfl rfl) _ _ q81 _ _ (@Tropic.spot_intro _ _ 3 _ 207 rfl rfl) (@Mist.Rule.log_inv _))
   have q85 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                               (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                               (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                               (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                               (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                               (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                               (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 6 q12 207 rfl rfl
   have q86 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                               (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                               (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                               (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                               (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                               (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                               (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 7 q13 207 rfl rfl
   have q87 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                               (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                               (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                               (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                               (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                               (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                               (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 8 q14 207 rfl rfl
   have q88 := Tropic.Lin.radd _ _ _ _ q85 _ _ q86 _ _ q87 (@Eq.refl ℝ q14)
   have q89 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 q17 207 rfl rfl) _ _ (@Tropic.spot_intro _ _ 10 q16 207 rfl rfl) _ _ q87 (Tropic.Op.subRow Mist.kit q14 q16)
   have q90 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q88) _ q89
   have q91 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                               (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                               (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                               (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                               (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                               (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                               (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 4 q11 207 rfl rfl
   have q92 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                               (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                               (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                               (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                               (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                               (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                               (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 5 (Real.log q3) 207 rfl rfl
   have q93 := Tropic.Lin.rscale _ _ _ _ q91 _ _ q92 _ _ (Mist.Rule.log_pow q3 2)
   have q94 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q83 _ q84) _ (Tropic.Lin.rzPlus _ _ _ q93 _ q90)
   have q95 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                               (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                               (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                               (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                               (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                               (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                               (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 10 q16 207 rfl rfl
   have q96 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                               (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                               (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                               (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                               (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                               (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                               (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 11 q18 207 rfl rfl
   have q97 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                               (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                               (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                               (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                               (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                               (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                               (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 12 q19 207 rfl rfl
   have q98 := Tropic.Lin.radd _ _ _ _ q95 _ _ q96 _ _ q97 (@Eq.refl ℝ q19)
   have q99 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 13 q22 207 rfl rfl) _ _ (@Tropic.spot_intro _ _ 14 q21 207 rfl rfl) _ _ q97 (Tropic.Op.subRow Mist.kit q19 q21)
   have q100 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q98) _ q99
   have q101 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 16 q26 207 rfl rfl
   have q102 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 17 q25 207 rfl rfl
   have q103 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 15 q23 207 rfl rfl
   have q104 := Tropic.Lin.radd _ _ _ _ q101 _ _ q102 _ _ q103 (Tropic.Op.subRow Mist.kit q23 q25)
   have q105 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 18 q27 207 rfl rfl) _ _ q102 _ _ (@Tropic.spot_intro _ _ 2 _ 207 rfl rfl) (Tropic.Op.subRow Mist.kit (Real.log q9) q25)
   have q106 := Tropic.Lin.rzPlus _ _ _ q104 _ (Tropic.Lin.rzNeg _ _ _ q105)
   have q107 := Tropic.Lin.radd _ _ _ _ q91 _ _ (@Tropic.spot_intro _ _ 14 q21 207 rfl rfl) _ _ q103 rfl
   have q108 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q107) _ q106
   have q109 := Tropic.Lin.rzPlus _ _ _ q94 _ (Tropic.Lin.rzPlus _ _ _ q100 _ q108)
   have q110 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 19 q29 207 rfl rfl
   have q111 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 20 (Real.log q30) 207 rfl rfl
   have q112 := Tropic.Lin.req _ _ _ _ q110 _ _ q111 (Mist.Rule.eq_log _ _ (PV.Peak.eq hi))
   have q113 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q112) 2
   have q114 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 21 q32 207 rfl rfl
   have q115 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 22 (Real.log q33) 207 rfl rfl
   have q116 := Tropic.Lin.req _ _ _ _ q114 _ _ q115 (Mist.Rule.eq_log _ _ (PV.Peak.eq hj))
   have q117 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q116) 2
   have q118 := Tropic.Lin.req _ _ _ _ q96 _ _ (@Tropic.spot_intro _ _ 24 q37 207 rfl rfl) (Mist.Rule.eq_log _ _ (PV.Peak.eq hl))
   have q119 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 25 (Tropic.Op.sub Mist.kit q39 (Real.log K)) 207 rfl rfl
   have q120 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 26 q39 207 rfl rfl
   have q121 := Tropic.Lin.radd _ _ _ _ q119 _ _ q82 _ _ q120 (Tropic.Op.subRow Mist.kit q39 (Real.log K))
   have q122 := Tropic.Lin.rzPlus _ _ _ q118 _ (Tropic.Lin.rzTimes _ _ _ q121 6)
   have q123 := Tropic.Lin.req _ _ _ _ q86 _ _ (@Tropic.spot_intro _ _ 23 q35 207 rfl rfl) (Mist.Rule.eq_log _ _ (PV.Peak.eq hk))
   have q124 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q113 _ q117) _ (Tropic.Lin.rzPlus _ _ _ q123 _ q122)
   have q125 := Tropic.Lin.radd _ _ _ _ q85 _ _ (@Tropic.spot_intro _ _ 27 _ 207 rfl rfl) _ _ (@Tropic.spot_intro _ _ 29 q42 207 rfl rfl) rfl
   have q126 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 30 q45 207 rfl rfl
   have q127 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 31 q44 207 rfl rfl
   have q128 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 29 q42 207 rfl rfl
   have q129 := Tropic.Lin.radd _ _ _ _ q126 _ _ q127 _ _ q128 (Tropic.Op.subRow Mist.kit q42 q44)
   have q130 := Tropic.Lin.rzPlus _ _ _ q125 _ (Tropic.Lin.rzNeg _ _ _ q129)
   have q131 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 27 _ 207 rfl rfl) _ _ (@Tropic.spot_intro _ _ 28 _ 207 rfl rfl) 1 2 (@Mist.Rule.log_pow q40 2))) _ q130
   have q132 := Tropic.Lin.radd _ _ _ _ q127 _ _ (@Tropic.spot_intro _ _ 32 _ 207 rfl rfl) _ _ (@Tropic.spot_intro _ _ 34 q48 207 rfl rfl) rfl
   have q133 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 35 q51 207 rfl rfl
   have q134 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 36 q50 207 rfl rfl
   have q135 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 34 q48 207 rfl rfl
   have q136 := Tropic.Lin.radd _ _ _ _ q133 _ _ q134 _ _ q135 (Tropic.Op.subRow Mist.kit q48 q50)
   have q137 := Tropic.Lin.rzPlus _ _ _ q132 _ (Tropic.Lin.rzNeg _ _ _ q136)
   have q138 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 32 _ 207 rfl rfl) _ _ (@Tropic.spot_intro _ _ 33 _ 207 rfl rfl) 1 2 (@Mist.Rule.log_pow q46 2))) _ q137
   have q139 := Tropic.Lin.rzPlus _ _ _ q124 _ (Tropic.Lin.rzPlus _ _ _ q131 _ q138)
   have q140 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 37 q53 207 rfl rfl
   have q141 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 38 q55 207 rfl rfl
   have q142 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 39 q56 207 rfl rfl
   have q143 := Tropic.Lin.radd _ _ _ _ q140 _ _ q141 _ _ q142 (@Eq.refl ℝ q56)
   have q144 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 40 _ 207 rfl rfl) _ _ (@Tropic.spot_intro _ _ 41 q58 207 rfl rfl) _ _ q142 (Tropic.Op.subRow Mist.kit q56 q58)
   have q145 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q143) _ q144
   have q146 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 28 _ 207 rfl rfl) _ _ q111 _ _ (@Tropic.spot_intro _ _ 42 q59 207 rfl rfl) rfl
   have q147 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q146) 2
   have q148 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 43 (Tropic.Op.sub Mist.kit q59 q61) 207 rfl rfl
   have q149 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 44 q61 207 rfl rfl
   have q150 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 42 q59 207 rfl rfl
   have q151 := Tropic.Lin.radd _ _ _ _ q148 _ _ q149 _ _ q150 (Tropic.Op.subRow Mist.kit q59 q61)
   have q152 := Tropic.Lin.rzPlus _ _ _ q147 _ (Tropic.Lin.rzTimes _ _ _ q151 2)
   have q153 := Mist.Rule.eq_log _ _ (@AV.weight_para qi2 _ qi1 qi3 w t.base u.base)
   have q154 := Tropic.Lin.req _ _ _ _ q134 _ _ (@Tropic.spot_intro _ _ 41 q58 207 rfl rfl) q153
   have q155 := Tropic.Lin.rzPlus _ _ _ q145 _ (Tropic.Lin.rzPlus _ _ _ q154 _ q152)
   have q156 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 33 _ 207 rfl rfl) _ _ q115 _ _ (@Tropic.spot_intro _ _ 46 q62 207 rfl rfl) rfl
   have q157 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q156) 2
   have q158 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 45 _ 207 rfl rfl) _ _ q120 _ _ q149 (Tropic.Op.subRow Mist.kit q61 q39)
   have q159 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q158 2) _ q157
   have q160 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 49 (Tropic.Op.sub Mist.kit q64 q39) 207 rfl rfl
   have q161 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 48 q64 207 rfl rfl
   have q162 := Tropic.Lin.radd _ _ _ _ q160 _ _ q120 _ _ q161 (Tropic.Op.subRow Mist.kit q64 q39)
   have q163 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 50 q67 207 rfl rfl) _ _ q120 _ _ (@Tropic.spot_intro _ _ 3 _ 207 rfl rfl) (Mist.Rule.log_inv q38)
   have q164 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q162 2) _ (Tropic.Lin.rzTimes _ _ _ q163 2)
   have q165 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 47 q65 207 rfl rfl) _ _ q161 _ _ (@Tropic.spot_intro _ _ 46 q62 207 rfl rfl) (Tropic.Op.subRow Mist.kit q62 q64)
   have q166 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q165 2) _ q164
   have q167 := Tropic.Lin.rzPlus _ _ _ q155 _ (Tropic.Lin.rzPlus _ _ _ q159 _ q166)
   have q168 := Tropic.Lin.radd _ _ _ _ q140 _ _ (@Tropic.spot_intro _ _ 23 q35 207 rfl rfl) _ _ (@Tropic.spot_intro _ _ 51 q68 207 rfl rfl) rfl
   have q169 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 52 q71 207 rfl rfl
   have q170 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 53 q70 207 rfl rfl
   have q171 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 51 q68 207 rfl rfl
   have q172 := Tropic.Lin.radd _ _ _ _ q169 _ _ q170 _ _ q171 (Tropic.Op.subRow Mist.kit q68 q70)
   have q173 := Tropic.Lin.rzPlus _ _ _ q168 _ (Tropic.Lin.rzNeg _ _ _ q172)
   have q174 := Tropic.Lin.radd _ _ _ _ q141 _ _ (@Tropic.spot_intro _ _ 24 q37 207 rfl rfl) _ _ (@Tropic.spot_intro _ _ 55 q72 207 rfl rfl) rfl
   have q175 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 56 q75 207 rfl rfl
   have q176 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 57 q74 207 rfl rfl
   have q177 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 55 q72 207 rfl rfl
   have q178 := Tropic.Lin.radd _ _ _ _ q175 _ _ q176 _ _ q177 (Tropic.Op.subRow Mist.kit q72 q74)
   have q179 := Tropic.Lin.rzPlus _ _ _ q174 _ (Tropic.Lin.rzNeg _ _ _ q178)
   have q180 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 54 (Tropic.Op.sub Mist.kit q67 q70) 207 rfl rfl
   have q181 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 50 q67 207 rfl rfl
   have q182 := Tropic.Lin.radd _ _ _ _ q180 _ _ q170 _ _ q181 (Tropic.Op.subRow Mist.kit q67 q70)
   have q183 := Tropic.Lin.rzPlus _ _ _ q173 _ (Tropic.Lin.rzPlus _ _ _ q182 _ q179)
   have q184 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.req _ _ _ _ q92 _ _ (@Tropic.spot_intro _ _ 59 _ 207 rfl rfl) (@Mist.Rule.eq_log q3 q77 (@Mist.Abs.inv _ _ _ q2))) 2
   have q185 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 59 _ 207 rfl rfl) _ _ (@Tropic.spot_intro _ _ 60 _ 207 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 207 rfl rfl)
     (@Mist.Rule.log_inv q76)) 2) _ q184
   have q186 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 58 _ 207 rfl rfl) _ _ q176 _ _ q181 (Tropic.Op.subRow Mist.kit q67 q74)
   have q187 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 62 (Tropic.Op.sub Mist.kit q78 q80) 207 rfl rfl
   have q188 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 63 q80 207 rfl rfl
   have q189 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 61 q78 207 rfl rfl
   have q190 := Tropic.Lin.radd _ _ _ _ q187 _ _ q188 _ _ q189 (Tropic.Op.subRow Mist.kit q78 q80)
   have q191 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q190) 2
   have q192 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (X.coord t.base i) (X.coord u.base j)
   have q193 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ _ 60 _ 207 rfl rfl) _ _ q188 (Mist.Rule.eq_log _ _ q192)
   have q194 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q193) 2
   have q195 := Tropic.Lin.radd _ _ _ _ q110 _ _ q114 _ _ q189 rfl
   have q196 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q195 2) _ (Tropic.Lin.rzPlus _ _ _ q191 _ q194)
   have q197 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q186 _ q185) _ q196
   have q198 := Tropic.Lin.rzPlus _ _ _ q167 _ (Tropic.Lin.rzPlus _ _ _ q183 _ q197)
   have q199 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q109 _ q139) _ q198
   have q200 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q201 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 3 (Tropic.Step.zero Mist.kit) 207 rfl rfl
   have q202 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 207 3)) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q201 q200) 3
   have q203 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q199) _ q202
   have q206 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q52
   have q208 := fun (q205 : Tropic.Good Mist.kit false false q52) => @Iff.mp (0 < q52) (¬Tropic.Good Mist.kit true true q52) q206 (@AV.weight_pos qi2 _ qi1 qi3 w q5) (Tropic.Step.of_zero Mist.kit q52 true q205)
   have q210 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q54
   have q212 := fun (q209 : Tropic.Good Mist.kit false false q54) => @Iff.mp (0 < q54) (¬Tropic.Good Mist.kit true true q54) q210 (@AV.weight_pos qi2 _ qi1 qi3 w q7) (Tropic.Step.of_zero Mist.kit q54 true q209)
   have q215 := fun (q213 : ¬Tropic.Good Mist.kit true false q52) => @Iff.mp (0 < q52) (¬Tropic.Good Mist.kit true true q52) q206 (@AV.weight_pos qi2 _ qi1 qi3 w q5) (Tropic.Step.sign_cover _ _ q213)
   have q218 := fun (q216 : ¬Tropic.Good Mist.kit true false q54) => @Iff.mp (0 < q54) (¬Tropic.Good Mist.kit true true q54) q210 (@AV.weight_pos qi2 _ qi1 qi3 w q7) (Tropic.Step.sign_cover _ _ q216)
   have q219 := Tropic.Step.prod_sign _ _ _ q57 rfl _ _ (Classical.byContradiction q215) (Classical.byContradiction q218)
   have q220 := Mist.Rule.eq_sign _ _ true (@AV.weight_para qi2 _ qi1 qi3 w t.base u.base)
   have q225 := fun (q204 : Tropic.Good Mist.kit false false q4) => have q221 := (Tropic.Step.prod_left Mist.kit q4 q41 q43 rfl q204 :); have q222 := (Tropic.Step.prod_left Mist.kit q43 q47 q49 (@Eq.refl ℝ q49) q221 :);
     have q223 := (@Iff.mp (Tropic.Good Mist.kit true true q49) (Tropic.Good Mist.kit true true q57) q220 (Tropic.Step.of_zero Mist.kit q49 true q222) :);
     (Tropic.Step.prod_nz Mist.kit q52 q54 q57 rfl q208 q212 (Tropic.Step.sign_zero _ _ q219 q223) :)
   have q233 := fun (q227 : Tropic.Good Mist.kit false false q40) => have q228 := (@Iff.mpr (Tropic.Good Mist.kit false false q41) (Tropic.Good Mist.kit false false q40) (Tropic.Step.pow_zero_link Mist.kit q40 q41 1 rfl) q227 :);
     have q229 := (Tropic.Step.prod_right Mist.kit q4 q41 q43 (@Eq.refl ℝ q43) q228 :); have q230 := (Tropic.Step.prod_left Mist.kit q43 q47 q49 (@Eq.refl ℝ q49) q229 :); have q231 := (@Iff.mp (Tropic.Good Mist.kit true true q49)
     (Tropic.Good Mist.kit true true q57) q220 (Tropic.Step.of_zero Mist.kit q49 true q230) :); (Tropic.Step.prod_nz Mist.kit q52 q54 q57 rfl q208 q212 (Tropic.Step.sign_zero _ _ q219 q231) :)
   have q235 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q30
   have q236 := @Iff.mp (1 ≤ q30) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q30)) q235 (PV.one_le_size X.toPV w t.base)
   have q238 := fun (q234 : Tropic.Good Mist.kit false false q30) => have q237 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q30 true q236 (Tropic.Step.of_zero Mist.kit q30 true q234) :); (Tropic.Step.pos_one _ q237 :)
   have q240 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q40
   have q242 := fun (q239 : ¬Tropic.Good Mist.kit true false q40) => @Iff.mp (0 < q40) (¬Tropic.Good Mist.kit true true q40) q240 (@AV.weight_pos qi2 _ qi1 qi3 w t.base) (Tropic.Step.sign_cover _ _ q239)
   have q243 := @Iff.mp (Tropic.Good Mist.kit true false q28) (Tropic.Good Mist.kit true false q30) (Mist.Rule.eq_sign _ _ false (PV.Peak.eq hi)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q244 := Tropic.Step.prod_sign _ _ _ q60 (@Eq.refl ℝ q60) _ _ (Classical.byContradiction q242) q243
   have q245 := Tropic.Step.inv_good Mist.kit q38 q66 rfl true true
   have q248 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q66 q69)) (Tropic.Op.leSub Mist.kit q66 q69) (@AV.weight_lower qi2 _ qi1 qi3 w q5)
   have q250 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q60 q38)) (Tropic.Op.leSub Mist.kit q60 q38) (@AV.weight_upper qi2 _ qi1 qi3 w t.base)
   have q253 := fun (q226 : Tropic.Good Mist.kit false false q6) => have q246 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q34) (Mist.Rule.eq_sign _ _ true (PV.Peak.eq hk))
     (Tropic.Step.of_zero Mist.kit q6 true q226) :); have q247 := (Tropic.Step.prod_sign _ _ _ q69 (@Eq.refl ℝ q69) _ _ (Classical.byContradiction q215) q246 :); have q249 := (Iff.mp q245 (Mist.Rule.bridge_nn q66 q69 true q248 q247) :);
     have q251 := (Tropic.Step.sign_zero _ _ q244 (Mist.Rule.bridge_nn q60 q38 true q250 q249) :); (Tropic.Step.prod_nz Mist.kit q40 q30 q60 rfl q233 q238 q251 :)
   have q254 := Tropic.Step.prod_nz Mist.kit q4 q6 q15 rfl q225 q253
   have q255 := Tropic.Step.of_zero Mist.kit q17 true (Mist.Rule.log_mul _ _ _ rfl q254)
   have q256 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 9 q17 207 rfl rfl
   have q260 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q66 q73)) (Tropic.Op.leSub Mist.kit q66 q73) (@AV.weight_lower qi2 _ qi1 qi3 w q7)
   have q264 := fun (q257 : Tropic.Good Mist.kit false false q8) => have q258 := (@Iff.mp (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q36) (Mist.Rule.eq_sign _ _ true (PV.Peak.eq hl))
     (Tropic.Step.of_zero Mist.kit q8 true q257) :); have q259 := (Tropic.Step.prod_sign _ _ _ q73 (@Eq.refl ℝ q73) _ _ (Classical.byContradiction q218) q258 :); have q261 := (Iff.mp q245 (Mist.Rule.bridge_nn q66 q73 true q260 q259) :);
     have q262 := (Tropic.Step.sign_zero _ _ q244 (Mist.Rule.bridge_nn q60 q38 true q250 q261) :); (Tropic.Step.prod_nz Mist.kit q40 q30 q60 rfl q233 q238 q262 :)
   have q265 := Tropic.Step.prod_nz Mist.kit q15 q8 q20 (@Eq.refl ℝ q20) q254 q264
   have q266 := Tropic.Step.of_zero Mist.kit q22 true (Mist.Rule.log_mul _ _ _ rfl q265)
   have q267 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 13 q22 207 rfl rfl
   have q268 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 9))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q256 q255) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 13))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q267 q266)
   have q273 := fun (q270 : Tropic.Good Mist.kit false false q28) => have q271 := (@Iff.mp (Tropic.Good Mist.kit true true q28) (Tropic.Good Mist.kit true true q30) (Mist.Rule.eq_sign _ _ true (PV.Peak.eq hi))
     (Tropic.Step.of_zero Mist.kit q28 true q270) :); have q272 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q30 true q236 q271 :); (Tropic.Step.pos_one _ q272 :)
   have q275 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q33
   have q276 := @Iff.mp (1 ≤ q33) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q33)) q275 (PV.one_le_size X.toPV w u.base)
   have q279 := fun (q274 : Tropic.Good Mist.kit false false q31) => have q277 := (@Iff.mp (Tropic.Good Mist.kit true true q31) (Tropic.Good Mist.kit true true q33) (Mist.Rule.eq_sign _ _ true (PV.Peak.eq hj))
     (Tropic.Step.of_zero Mist.kit q31 true q274) :); have q278 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q33 true q276 q277 :); (Tropic.Step.pos_one _ q278 :)
   have q280 := Tropic.Step.inv_good Mist.kit q76 q77 rfl true true
   have q281 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.inv ℂ Complex.instField (World.v w) q2)
   have q285 := @Iff.mp (Tropic.Good Mist.kit true false q76) (Tropic.Good Mist.kit true false q79) (Mist.Rule.eq_sign _ _ false q192) (@And.left _ _ (@Mist.Abs.basic _ _ _ q2))
   have q287 := fun (q269 : Tropic.Good Mist.kit false false q10) => have q282 := (@Iff.mp (Tropic.Good Mist.kit false false q10) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q10 1 rfl) q269 :);
     have q283 := (@Iff.mp (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q77) q281 (Tropic.Step.of_zero Mist.kit q3 true q282) :); have q284 := (@Iff.mp (Tropic.Good Mist.kit true true q76)
     (Tropic.Good Mist.kit true true q79) (Mist.Rule.eq_sign _ _ true q192) (Iff.mp q280 q283) :); (Tropic.Step.prod_nz Mist.kit q28 q31 q79 rfl q273 q279 (Tropic.Step.sign_zero _ _ q285 q284) :)
   have q288 := Tropic.Step.prod_nz Mist.kit q10 q20 q24 (@Eq.refl ℝ q24) q287 q265
   have q289 := Tropic.Step.of_zero Mist.kit q26 true (Mist.Rule.log_mul _ _ _ rfl q288)
   have q293 := fun (q290 : Tropic.Good Mist.kit true true q38) => have q291 := (Tropic.Step.sign_zero _ _ q244 (Mist.Rule.bridge_nn q60 q38 true q250 q290) :); (Tropic.Step.prod_nz Mist.kit q40 q30 q60 rfl q233 q238 q291 :)
   have q294 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q38 K)) (Tropic.Op.leSub Mist.kit q38 K) (Enough.slack hK)
   have q295 := Tropic.Lin.ofGood _ _ true q27 true _ _ q119 (Mist.Rule.bridge_lr q38 K false q294 q293)
   have q296 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 25))) q295 6
   have q297 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 16))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q101 q289) _ q296
   have q302 := fun (q298 : Tropic.Good Mist.kit false false q43) => have q299 := (Tropic.Step.prod_left Mist.kit q43 q47 q49 (@Eq.refl ℝ q49) q298 :); have q300 := (@Iff.mp (Tropic.Good Mist.kit true true q49)
     (Tropic.Good Mist.kit true true q57) q220 (Tropic.Step.of_zero Mist.kit q49 true q299) :); (Tropic.Step.prod_nz Mist.kit q52 q54 q57 rfl q208 q212 (Tropic.Step.sign_zero _ _ q219 q300) :)
   have q303 := Tropic.Step.of_zero Mist.kit q45 false (Mist.Rule.log_mul _ _ _ rfl q302)
   have q307 := fun (q304 : Tropic.Good Mist.kit false false q49) => have q305 := (@Iff.mp (Tropic.Good Mist.kit true true q49) (Tropic.Good Mist.kit true true q57) q220 (Tropic.Step.of_zero Mist.kit q49 true q304) :);
     (Tropic.Step.prod_nz Mist.kit q52 q54 q57 rfl q208 q212 (Tropic.Step.sign_zero _ _ q219 q305) :)
   have q308 := Tropic.Step.of_zero Mist.kit q51 false (Mist.Rule.log_mul _ _ _ rfl q307)
   have q309 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 40 (Tropic.Op.sub Mist.kit q56 q58) 207 rfl rfl
   have q310 := Tropic.Step.prod_nz Mist.kit q52 q54 q57 rfl q208 q212
   have q311 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q56 q58) true (Mist.Rule.log_mul _ _ _ rfl q310)
   have q312 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 207 35)) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q133 q308) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 40))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q309 q311)
   have q313 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 207 30)) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q126 q303) _ q312
   have q314 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q203 _ q268) _ (Tropic.Lin.plus _ _ _ _ _ q297 _ q313)
   have q315 := Tropic.Step.prod_nz Mist.kit q40 q30 q60 rfl q233 q238
   have q316 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q59 q61) true (Mist.Rule.log_mul _ _ _ rfl q315)
   have q317 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 43))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q148 q316) 2
   have q320 := fun (q318 : Tropic.Good Mist.kit true true q60) => Tropic.Step.prod_nz Mist.kit q40 q30 q60 rfl q233 q238 (Tropic.Step.sign_zero _ _ q244 q318)
   have q321 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 45 (Tropic.Op.sub Mist.kit q61 q39) 207 rfl rfl
   have q322 := Tropic.Lin.ofGood _ _ true q27 true _ _ q321 (Mist.Rule.bridge_lr q60 q38 false q250 q320)
   have q323 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 45))) q322 2
   have q329 := fun (q324 : Tropic.Good Mist.kit false false q46) => have q325 := (@Iff.mpr (Tropic.Good Mist.kit false false q47) (Tropic.Good Mist.kit false false q46) (Tropic.Step.pow_zero_link Mist.kit q46 q47 1 rfl) q324 :);
     have q326 := (Tropic.Step.prod_right Mist.kit q43 q47 q49 (@Eq.refl ℝ q49) q325 :); have q327 := (@Iff.mp (Tropic.Good Mist.kit true true q49) (Tropic.Good Mist.kit true true q57) q220 (Tropic.Step.of_zero Mist.kit q49 true q326) :);
     (Tropic.Step.prod_nz Mist.kit q52 q54 q57 rfl q208 q212 (Tropic.Step.sign_zero _ _ q219 q327) :)
   have q332 := fun (q330 : Tropic.Good Mist.kit false false q33) => have q331 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q33 true q276 (Tropic.Step.of_zero Mist.kit q33 true q330) :); (Tropic.Step.pos_one _ q331 :)
   have q333 := Tropic.Step.prod_nz Mist.kit q46 q33 q63 rfl q329 q332
   have q334 := Tropic.Step.of_zero Mist.kit q65 true (Mist.Rule.log_mul _ _ _ rfl q333)
   have q335 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 47 q65 207 rfl rfl
   have q336 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 47))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q335 q334) 2
   have q339 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q46
   have q341 := fun (q338 : ¬Tropic.Good Mist.kit true false q46) => @Iff.mp (0 < q46) (¬Tropic.Good Mist.kit true true q46) q339 (@AV.weight_pos qi2 _ qi1 qi3 w u.base) (Tropic.Step.sign_cover _ _ q338)
   have q342 := @Iff.mp (Tropic.Good Mist.kit true false q31) (Tropic.Good Mist.kit true false q33) (Mist.Rule.eq_sign _ _ false (PV.Peak.eq hj)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q343 := Tropic.Step.prod_sign _ _ _ q63 (@Eq.refl ℝ q63) _ _ (Classical.byContradiction q341) q342
   have q345 := fun (q337 : Tropic.Good Mist.kit true true q63) => Tropic.Step.prod_nz Mist.kit q46 q33 q63 rfl q329 q332 (Tropic.Step.sign_zero _ _ q343 q337)
   have q346 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q63 q38)) (Tropic.Op.leSub Mist.kit q63 q38) (@AV.weight_upper qi2 _ qi1 qi3 w u.base)
   have q347 := Tropic.Lin.ofGood _ _ true q27 true _ _ q160 (Mist.Rule.bridge_lr q63 q38 false q346 q345)
   have q348 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 49))) q347 2
   have q349 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q317 _ q323) _ (Tropic.Lin.plus _ _ _ _ _ q336 _ q348)
   have q355 := fun (q350 : Tropic.Good Mist.kit false false q34) => have q351 := (Tropic.Step.prod_sign _ _ _ q69 rfl _ _ (Classical.byContradiction q215) (Tropic.Step.of_zero Mist.kit q34 true q350) :); have q352 := (Iff.mp q245
     (Mist.Rule.bridge_nn q66 q69 true q248 q351) :); have q353 := (Tropic.Step.sign_zero _ _ q244 (Mist.Rule.bridge_nn q60 q38 true q250 q352) :); (Tropic.Step.prod_nz Mist.kit q40 q30 q60 rfl q233 q238 q353 :)
   have q356 := Tropic.Step.prod_nz Mist.kit q52 q34 q69 rfl q208 q355
   have q357 := Tropic.Step.of_zero Mist.kit q71 false (Mist.Rule.log_mul _ _ _ rfl q356)
   have q361 := fun (q358 : Tropic.Good Mist.kit true true q66) => have q359 := (Mist.Rule.bridge_nn q60 q38 true q250 (@Iff.mp _ _ q245 q358) :);
     (Tropic.Step.prod_nz Mist.kit q40 q30 q60 rfl q233 q238 (Tropic.Step.sign_zero _ _ q244 q359) :)
   have q362 := Tropic.Lin.ofGood _ _ true q27 true _ _ q180 (Mist.Rule.bridge_lr q66 q69 false q248 q361)
   have q363 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 207 52)) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q169 q357) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 54))) q362
   have q369 := fun (q364 : Tropic.Good Mist.kit false false q36) => have q365 := (Tropic.Step.prod_sign _ _ _ q73 rfl _ _ (Classical.byContradiction q218) (Tropic.Step.of_zero Mist.kit q36 true q364) :); have q366 := (Iff.mp q245
     (Mist.Rule.bridge_nn q66 q73 true q260 q365) :); have q367 := (Tropic.Step.sign_zero _ _ q244 (Mist.Rule.bridge_nn q60 q38 true q250 q366) :); (Tropic.Step.prod_nz Mist.kit q40 q30 q60 rfl q233 q238 q367 :)
   have q370 := Tropic.Step.prod_nz Mist.kit q54 q36 q73 rfl q212 q369
   have q371 := Tropic.Step.of_zero Mist.kit q75 false (Mist.Rule.log_mul _ _ _ rfl q370)
   have q372 := Tropic.Step.prod_nz Mist.kit q28 q31 q79 rfl q273 q279
   have q373 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q78 q80) false (Mist.Rule.log_mul _ _ _ rfl q372)
   have q374 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 207 62)) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q187 q373) 2
   have q375 := Tropic.spot_intro Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                q11) fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                                (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                                (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                                (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27
                                                (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41))
                                                (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47
     (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53) (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h =>
     q58) (Tropic.fork Mist.kit 42 (fun h => q59) fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62)
     fun h => q65)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68))
     (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57
     (Tropic.fork Mist.kit 56 (fun h => q75) fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78)
     (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) 58 (Tropic.Op.sub Mist.kit q67 q74) 207 rfl rfl
   have q376 := Tropic.Lin.ofGood _ _ true q27 true _ _ q375 (Mist.Rule.bridge_lr q66 q73 false q260 q361)
   have q377 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 58))) q376 _ q374
   have q378 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 207 56)) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q175 q371) _ q377
   have q379 := Tropic.Lin.plus _ _ _ _ _ q349 _ (Tropic.Lin.plus _ _ _ _ _ q363 _ q378)
   have q384 := Tropic.Step.prod_sign Mist.kit q4 q6 q15 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q385 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord q7 l)
   have q386 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q20) false false q384 (And.left q385)
   have q387 := Tropic.Step.prod_sign _ _ _ _ rfl false false (Tropic.Step.pow_even Mist.kit q3 q10 1 rfl) q386
   have q389 := fun (q383 : Tropic.Good Mist.kit true true q24) => Tropic.Step.prod_nz Mist.kit q10 q20 q24 (@Eq.refl ℝ q24) q287 q265 (Tropic.Step.sign_zero _ _ q387 q383)
   have q391 := fun (q1 : (¬(K ^ 6)⁻¹ ≤ q3 ^ 2 * (q4 * q6 * q8) :)) => have q382 := (fun (q380 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q24)) => have q381 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
     (Tropic.Op.sub Mist.kit q9 q24)) (Tropic.Op.leSub Mist.kit q9 q24) q380 :); (q1 q381 :) :);
     (Tropic.Lin.finish Mist.kit ({ base := 207, env := Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log
                                      (Tropic.Op.pow Mist.kit K 6)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q11)
                                      fun h => Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => q13))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q14) fun h => q17)
                                      (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q18)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q23))))
                                      (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q29))
                                      (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q30) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q35))) (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 25
                                      (Tropic.fork Mist.kit 24 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q39 (Real.log K)) (Tropic.fork Mist.kit 26 (fun h => q39) fun h => Real.log q41)) (Tropic.fork Mist.kit 29
                                      (Tropic.fork Mist.kit 28 (fun h => Real.log q40) fun h => q42) (Tropic.fork Mist.kit 30 (fun h => q45) fun h => q44))))) (Tropic.fork Mist.kit 47 (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 35
        (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log q47) fun h => Real.log q46) (Tropic.fork Mist.kit 34 (fun h => q48) fun h => q51)) (Tropic.fork Mist.kit 37 (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53)
        (Tropic.fork Mist.kit 38 (fun h => q55) fun h => q56))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q56 q58) fun h => q58) (Tropic.fork Mist.kit 42 (fun h => q59)
        fun h => Tropic.Op.sub Mist.kit q59 q61)) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 44 (fun h => q61) fun h => Tropic.Op.sub Mist.kit q61 q39) (Tropic.fork Mist.kit 46 (fun h => q62) fun h => q65)))) (Tropic.fork Mist.kit 55
        (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => q64) fun h => Tropic.Op.sub Mist.kit q64 q39) (Tropic.fork Mist.kit 50 (fun h => q67) fun h => q68)) (Tropic.fork Mist.kit 53
        (Tropic.fork Mist.kit 52 (fun h => q71) fun h => q70) (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit q67 q70) fun h => q72))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57 (Tropic.fork Mist.kit 56 (fun h => q75)
        fun h => q74) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit q67 q74) fun h => Real.log q77)) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Real.log q76) fun h => q78) (Tropic.fork Mist.kit 62 (fun h =>
        Tropic.Op.sub Mist.kit q78 q80) fun h => q80))))) }) true q27 true (Tropic.Pack.spot (Nat.pow 207 18)) (@Tropic.spot_intro _ _ 18 _ 207 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 207 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 207 1)) 6))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 2)) (Tropic.Pack.spot (Nat.pow 207 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 3)))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 207 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 207 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 207 6)) (Tropic.Pack.spot (Nat.pow 207 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 9)) (Tropic.Pack.spot
        (Nat.pow 207 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 10)) (Tropic.Pack.spot
        (Nat.pow 207 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 13)) (Tropic.Pack.spot (Nat.pow 207 14))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 207 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 4)) (Tropic.Pack.spot (Nat.pow 207 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 15)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 16)) (Tropic.Pack.spot (Nat.pow 207 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 15)))) (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 18)) (Tropic.Pack.spot (Nat.pow 207 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 2))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 20))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 21))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 22))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 23)))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 207 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 24)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 25)) (Tropic.Pack.spot (Nat.pow 207 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 26)))) 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 207 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 207 28)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 6)) (Tropic.Pack.spot (Nat.pow 207 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 29))))
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 30)) (Tropic.Pack.spot (Nat.pow 207 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 29))))))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 207 32)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 207 33)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 207 31)) (Tropic.Pack.spot (Nat.pow 207 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 34)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 35)) (Tropic.Pack.spot
        (Nat.pow 207 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 34)))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 207 37)) (Tropic.Pack.spot (Nat.pow 207 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 39))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 40)) (Tropic.Pack.spot (Nat.pow 207 41)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 39))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 36)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 41)))) (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 28)) (Tropic.Pack.spot (Nat.pow 207 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 42))))) 2) (Tropic.Pack.times (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 43)) (Tropic.Pack.spot (Nat.pow 207 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 42)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 45)) (Tropic.Pack.spot (Nat.pow 207 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 44)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 207 33)) (Tropic.Pack.spot (Nat.pow 207 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 46))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 207 47)) (Tropic.Pack.spot (Nat.pow 207 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 46)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 49))
        (Tropic.Pack.spot (Nat.pow 207 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 48)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 50)) (Tropic.Pack.spot (Nat.pow 207 26)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 3)))) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 37)) (Tropic.Pack.spot (Nat.pow 207 23)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 51)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 52)) (Tropic.Pack.spot (Nat.pow 207 53))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 207 51)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 54)) (Tropic.Pack.spot (Nat.pow 207 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 50)))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 38)) (Tropic.Pack.spot (Nat.pow 207 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 55)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 207 56)) (Tropic.Pack.spot (Nat.pow 207 57))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 55)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 207 58)) (Tropic.Pack.spot (Nat.pow 207 57))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 50)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 59))
        (Tropic.Pack.spot (Nat.pow 207 60))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 3)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 59)))) 2)))
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 19)) (Tropic.Pack.spot (Nat.pow 207 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 61)))) 2) (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 62)) (Tropic.Pack.spot (Nat.pow 207 63))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 61))))) 2) (Tropic.Pack.times
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 60)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 63))))) 2))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 207 3)) 3)) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 207 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 16))) (Tropic.Pack.times (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 207 25))) 6)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 30)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 40))))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 43))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 45))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 47))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 49))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 52)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 207 54)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 207 56)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 207 58))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 207 62)) 2))))))
        (Tropic.Lin.plus _ _ _ _ _ q314 _ q379) 0 (@Tropic.checked _ _ _ 207 rfl rfl) (Mist.Rule.bridge_s q9 q24 false q382 q389) :)
   exact Classical.byContradiction q391)

variable [Finite σ]

private lemma chart_control (ht : PeakBound w R t) (hu : PeakBound w R u)
    (hi : X.Peak w t.base i) (hj : X.Peak w u.base j)
    (hK : Enough X w K) (k l : X.ι) :
    Control w R (chart t u i j k l) (K^6) := by
  have ha (ij) : Control w R ((t.pair u).aff (pairIdx (i,j)) ij) (K^2) := by
    obtain ⟨⟨i',j'⟩,rfl⟩ := (pairIdx).surjective ij
    have he : (t.pair u).aff (pairIdx (i,j)) (pairIdx (i',j')) =
        t.aff i i' * u.aff j j' := by
      simp only [PV.Inf.aff, PV.Inf.pair_coord, series_inverse, series_inv_mul]
      exact mul_mul_mul_comm ..
    rw [he]
    exact ((ht.bound hi i').mul (hu.bound hj j')).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                            let q3 := World.loss w 2
                                                            let q5 : ℝ := Tropic.Op.mul Mist.kit q3 q3
                                                            let q6 : ℝ := Tropic.Op.pow Mist.kit K 2
                                                            have q9 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
                                                            let q13 := Real.log q5
                                                            let q14 : ℝ := Tropic.Op.sub Mist.kit q13 (Real.log q6)
                                                            have q15 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) fun h =>
                                                                                                        Tropic.Op.add Mist.kit (Real.log q3) (Real.log q3)) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                                        (Real.log q3) (Real.log q3)) q13) fun h => q13)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h =>
                                                              Real.log K) (Tropic.fork Mist.kit 6 (fun h => q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))) }) 0 (Real.log q3) 23 rfl rfl
                                                            have q16 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) fun h =>
                                                                                                        Tropic.Op.add Mist.kit (Real.log q3) (Real.log q3)) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                                        (Real.log q3) (Real.log q3)) q13) fun h => q13)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h =>
                                                              Real.log K) (Tropic.fork Mist.kit 6 (fun h => q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))) }) 1 (Tropic.Op.add Mist.kit (Real.log q3)
                                                              (Real.log q3)) 23 rfl rfl
                                                            have q17 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q3))
                                                            have q18 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) fun h =>
                                                                                                        Tropic.Op.add Mist.kit (Real.log q3) (Real.log q3)) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                                        (Real.log q3) (Real.log q3)) q13) fun h => q13)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h =>
                                                              Real.log K) (Tropic.fork Mist.kit 6 (fun h => q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))) }) 2 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                              (Real.log q3)) q13) 23 rfl rfl
                                                            have q19 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) fun h =>
                                                                                                        Tropic.Op.add Mist.kit (Real.log q3) (Real.log q3)) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                                        (Real.log q3) (Real.log q3)) q13) fun h => q13)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h =>
                                                              Real.log K) (Tropic.fork Mist.kit 6 (fun h => q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))) }) 3 q13 23 rfl rfl
                                                            have q20 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q3)) q13
                                                            have q21 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q16 q20)
                                                            have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q15 _ _ q16 q17) _ q21
                                                            have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 6 q14 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 23 rfl rfl) _ _ q19 (Tropic.Op.subRow Mist.kit q13 (Real.log q6))
                                                            have q24 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log K)
                                                            have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 23 rfl rfl) _ _ q15 q24
                                                            have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ (Tropic.Lin.rzTimes _ _ _ q25 2)
                                                            have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 4 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 23 rfl rfl) 1 2
                                                              (@Mist.Rule.log_pow K 2)) _ q26
                                                            have q28 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q27)
                                                            have q33 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 K)) (Tropic.Op.leSub Mist.kit q3 K) (Enough.loss hK)
                                                            have q34 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) fun h =>
                                                                                                        Tropic.Op.add Mist.kit (Real.log q3) (Real.log q3)) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                                        (Real.log q3) (Real.log q3)) q13) fun h => q13)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h =>
                                                              Real.log K) (Tropic.fork Mist.kit 6 (fun h => q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))) }) 7 (Tropic.Op.sub Mist.kit (Real.log q3)
                                                              (Real.log K)) 23 rfl rfl
                                                            have q51 := fun (q49 : ¬Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q49)
                                                            have q56 := fun (q1 : (¬q3 * q3 ≤ K ^ 2 :)) => have q8 := (fun (q4 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q6)) => have q7 := (@Iff.mpr _
                                                              (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q6)) (Tropic.Op.leSub Mist.kit q5 q6) q4 :); (q1 q7 :) :); have q31 := (fun
                                                              (q29 : Tropic.Good Mist.kit false false q5) => Mist.Rule.bridge_pn q5 q6 false q8 (Tropic.Step.pow_even Mist.kit K q6 1 rfl) (Tropic.Step.of_zero Mist.kit q5 true q29) :);
                                                              have q32 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q3)) q13) false (Mist.Rule.log_mul _ _ _ rfl q31) :);
                                                              have q44 := (fun (q12 : ¬Tropic.Good Mist.kit true true q3) => have q35 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q34 (Mist.Rule.bridge_lr q3 K false q33 q12) :);
                                                              have q36 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q35 2 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2))
                                                              (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q18 q32) _ q36 :); have q42 := (fun (q38 : Tropic.Good Mist.kit true true q6) => have q39 := (Tropic.Step.sign_zero _ _
                                                              (Tropic.Step.pow_even Mist.kit K q6 1 rfl) q38 :); have q40 := (@Iff.mp (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false K)
                                                              (Tropic.Step.pow_zero_link Mist.kit K q6 1 rfl) q39 :); have q41 := (Mist.Rule.bridge_nn q3 K true q33 (Tropic.Step.of_zero Mist.kit K true q40) :); (q12 q41 :) :);
                                                              (Tropic.Lin.finish Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit
                                                                                               (Real.log q3) (Real.log q3)) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q3)) q13)
                                                                                               fun h => q13)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h => Real.log K) (Tropic.fork Mist.kit 6 (fun h => q14)
                                                              fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))) }) true q14 true (Tropic.Pack.spot (Nat.pow 23 6)) (@Tropic.spot_intro _ _ 6 _ 23 rfl rfl) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 23 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 23 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                              (Nat.pow 23 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 5)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 23 7))) 2))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q37) 0 (@Tropic.checked _ _ _ 23 rfl rfl) (Mist.Rule.bridge_s q5 q6 false q8 q42) :) :); have q46 := (fun
                                                              (q10 : q3 = 2 ∧ ¬Mist.Ultra (World.v w)) => have q11 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2)))
                                                              (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left q10) :); (Mist.Rule.bridge_np q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q11) (Mist.Rule.pos_nat 0)
                                                              (Classical.byContradiction q44) :) :); have q47 := (And.left (Tropic.Op.orElim _ _ (World.loss_cases w 2) q46) :); have q48 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false
                                                              (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) q9 q47 :); have q52 := (Mist.Rule.bridge_nn q3 (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero _ _ false q48)
                                                              (Classical.byContradiction q51) :); have q53 := (Tropic.Step.sign_zero Mist.kit q3 q52 (Classical.byContradiction q44) :); have q54 := (Tropic.Step.of_zero Mist.kit q5 true
                                                              (Tropic.Step.prod_left Mist.kit q3 q3 q5 rfl q53) :); (Mist.Rule.bridge_pn q5 q6 false q8 (Tropic.Step.pow_even Mist.kit K q6 1 rfl) q54 :)
                                                            exact Classical.byContradiction q56))
  exact (gauss_homogeneous (X.addPoly_homogeneous k l) (sq_nonneg _)
    (X.addPoly_coeff_le w k l) ha).mono (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := World.loss w (Nat.cast (Finset.card (MvPolynomial.support (AV.addPoly X k l))))
                                             let q3 := (AV.slack X).toFun w
                                             let q4 : ℝ := Tropic.Op.mul Mist.kit q2 q3
                                             let q5 := Real.log q4
                                             let q6 : ℝ := Tropic.Op.pow Mist.kit (Tropic.Op.pow Mist.kit K 2) 2
                                             let q7 : ℝ := Tropic.Op.mul Mist.kit q4 q6
                                             let q8 := Real.log q7
                                             let q9 : ℝ := Tropic.Op.pow Mist.kit K 6
                                             let q10 : ℝ := Tropic.Op.sub Mist.kit q8 (Real.log q9)
                                             have q11 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h =>
                                                                                         Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h =>
                                                                                         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 5 (fun h => Real.log
                                                                                         (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q6)
                                               fun h => Tropic.Op.add Mist.kit q5 (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 11 (fun h => Real.log q9) fun h => q10) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                               (Real.log K)))) }) 0 (Real.log q2) 43 rfl rfl
                                             have q12 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h =>
                                                                                         Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h =>
                                                                                         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 5 (fun h => Real.log
                                                                                         (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q6)
                                               fun h => Tropic.Op.add Mist.kit q5 (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 11 (fun h => Real.log q9) fun h => q10) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                               (Real.log K)))) }) 1 (Real.log q3) 43 rfl rfl
                                             have q13 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h =>
                                                                                         Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h =>
                                                                                         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 5 (fun h => Real.log
                                                                                         (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q6)
                                               fun h => Tropic.Op.add Mist.kit q5 (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 11 (fun h => Real.log q9) fun h => q10) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                               (Real.log K)))) }) 2 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) 43 rfl rfl
                                             have q14 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))
                                             have q15 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h =>
                                                                                         Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h =>
                                                                                         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 5 (fun h => Real.log
                                                                                         (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q6)
                                               fun h => Tropic.Op.add Mist.kit q5 (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 11 (fun h => Real.log q9) fun h => q10) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                               (Real.log K)))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) 43 rfl rfl
                                             have q16 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h =>
                                                                                         Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h =>
                                                                                         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 5 (fun h => Real.log
                                                                                         (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q6)
                                               fun h => Tropic.Op.add Mist.kit q5 (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 11 (fun h => Real.log q9) fun h => q10) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                               (Real.log K)))) }) 4 q5 43 rfl rfl
                                             have q17 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5
                                             have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q13 q17)
                                             have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q14) _ q18
                                             have q20 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h =>
                                                                                         Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h =>
                                                                                         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 5 (fun h => Real.log
                                                                                         (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q6)
                                               fun h => Tropic.Op.add Mist.kit q5 (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 11 (fun h => Real.log q9) fun h => q10) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                               (Real.log K)))) }) 5 (Real.log (Tropic.Op.pow Mist.kit K 2)) 43 rfl rfl
                                             have q21 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h =>
                                                                                         Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h =>
                                                                                         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 5 (fun h => Real.log
                                                                                         (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q6)
                                               fun h => Tropic.Op.add Mist.kit q5 (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 11 (fun h => Real.log q9) fun h => q10) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                               (Real.log K)))) }) 6 (Real.log K) 43 rfl rfl
                                             have q22 := Tropic.Lin.rscale _ _ _ _ q20 _ _ q21 _ _ (Mist.Rule.log_pow K 2)
                                             have q23 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) 2
                                             have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 7 _ 43 rfl rfl) _ _ q20 1 2 (@Mist.Rule.log_pow _ 2))) _
                                               (@Tropic.Lin.radd _ _ q5 _ q16 _ _ (@Tropic.spot_intro _ _ 7 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ _ 8 _ 43 rfl rfl) rfl)
                                             have q25 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
                                             have q26 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h =>
                                                                                         Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h =>
                                                                                         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 5 (fun h => Real.log
                                                                                         (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q6)
                                               fun h => Tropic.Op.add Mist.kit q5 (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 11 (fun h => Real.log q9) fun h => q10) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                               (Real.log K)))) }) 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q6)) q8) 43 rfl rfl
                                             have q27 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h =>
                                                                                         Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h =>
                                                                                         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 5 (fun h => Real.log
                                                                                         (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q6)
                                               fun h => Tropic.Op.add Mist.kit q5 (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 11 (fun h => Real.log q9) fun h => q10) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                               (Real.log K)))) }) 10 q8 43 rfl rfl
                                             have q28 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h =>
                                                                                         Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h =>
                                                                                         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 5 (fun h => Real.log
                                                                                         (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q6)
                                               fun h => Tropic.Op.add Mist.kit q5 (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 11 (fun h => Real.log q9) fun h => q10) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                               (Real.log K)))) }) 8 (Tropic.Op.add Mist.kit q5 (Real.log q6)) 43 rfl rfl
                                             have q29 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q6)) q8
                                             have q30 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q26 _ _ q27 _ _ q28 q29)
                                             have q31 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 11 _ 43 rfl rfl) _ _ q21 _ _ (Mist.Rule.log_pow K 6)
                                             have q32 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 12 q10 43 rfl rfl) _ _ (@Tropic.spot_intro _ _ 11 _ 43 rfl rfl) _ _ q27 (Tropic.Op.subRow Mist.kit q8 (Real.log q9))
                                             have q33 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h =>
                                                                                         Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h =>
                                                                                         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 5 (fun h => Real.log
                                                                                         (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q6)
                                               fun h => Tropic.Op.add Mist.kit q5 (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 11 (fun h => Real.log q9) fun h => q10) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                               (Real.log K)))) }) 13 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) 43 rfl rfl
                                             have q34 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log K)
                                             have q35 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log K)
                                             have q36 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 14 _ 43 rfl rfl) _ _ q21 _ _ q12 q35
                                             have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q33 _ _ q21 _ _ q11 q34) _ q36
                                             have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q32) _ q37
                                             have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q31) _ q38
                                             have q40 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q39)
                                             have q56 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q3
                                             have q57 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q3)) q56 (Slack.one_le (AV.slack X) w)
                                             have q59 := fun (q55 : ¬Tropic.Good Mist.kit true false q3) => have q58 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q3 true q57 (Tropic.Step.sign_cover _ _ q55) :);
                                               (Tropic.Step.pos_one _ q58 :)
                                             have q61 := Tropic.Step.pow_even Mist.kit (Tropic.Op.pow Mist.kit K 2) q6 1 rfl
                                             have q65 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 K)) (Tropic.Op.leSub Mist.kit q2 K) (Enough.add hK k l)
                                             have q69 := fun (q67 : Tropic.Good Mist.kit true true q3) => have q68 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q3 true q57 q67 :); (Tropic.Step.pos_one _ q68 :)
                                             have q70 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 K)) (Tropic.Op.leSub Mist.kit q3 K) (Enough.slack hK)
                                             have q71 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h =>
                                                                                         Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h =>
                                                                                         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 5 (fun h => Real.log
                                                                                         (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q6)
                                               fun h => Tropic.Op.add Mist.kit q5 (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 11 (fun h => Real.log q9) fun h => q10) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                               (Real.log K)))) }) 14 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) 43 rfl rfl
                                             have q72 := Tropic.Lin.ofGood _ _ true q10 true _ _ q71 (Mist.Rule.bridge_lr q3 K false q70 q69)
                                             have q76 := Tropic.Step.pow_zero_link _ _ _ _ (@Eq.refl ℝ q6)
                                             have q77 := Tropic.Step.pow_zero_link Mist.kit K (Tropic.Op.pow Mist.kit K 2) 1 rfl
                                             have q86 := fun (q1 : (¬q2 * q3 * (K ^ 2) ^ 2 ≤ K ^ 6 :)) => have q44 := (fun (q42 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q9)) => have q43 := (@Iff.mpr _
                                               (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q9)) (Tropic.Op.leSub Mist.kit q7 q9) q42 :); (q1 q43 :) :); have q47 := (fun (q41 : Tropic.Good Mist.kit false false q4) =>
                                               have q45 := (Tropic.Step.prod_left Mist.kit q4 q6 q7 (@Eq.refl ℝ q7) q41 :); (Mist.Rule.bridge_pn q7 q9 false q44 (Tropic.Step.pow_even Mist.kit K q9 3 rfl)
                                               (Tropic.Step.of_zero Mist.kit q7 true q45) :) :); have q48 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) false
                                               (Mist.Rule.log_mul _ _ _ rfl q47) :); have q49 := (Tropic.Lin.plus _ _ _ _ _ q40 (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q15 q48) :); have q52 := (fun
                                               (q50 : Tropic.Good Mist.kit false false q7) => Mist.Rule.bridge_pn q7 q9 false q44 (Tropic.Step.pow_even Mist.kit K q9 3 rfl) (Tropic.Step.of_zero Mist.kit q7 true q50) :);
                                               have q53 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q6)) q8) false (Mist.Rule.log_mul _ _ _ rfl q52) :); have q64 := (fun
                                               (q54 : Tropic.Good Mist.kit true true q2) => have q60 := (Tropic.Step.prod_sign _ _ _ q4 rfl _ _ q54 (Classical.byContradiction q59) :);
                                               have q62 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q60 q61 :); (Mist.Rule.bridge_pn q7 q9 false q44 (Tropic.Step.pow_even Mist.kit K q9 3 rfl) q62 :) :);
                                               have q66 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q33 (Mist.Rule.bridge_lr q2 K false q65 q64) :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 43 13))) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 9))
                                               (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q26 q53) _ q73 :); have q84 := (fun (q75 : Tropic.Good Mist.kit true true q9) => have q78 := (Tropic.Step.sign_zero _ _
                                               (Tropic.Step.pow_even Mist.kit K q9 3 rfl) q75 :); have q79 := (@Iff.mp (Tropic.Good Mist.kit false false q9) (Tropic.Good Mist.kit false false K)
                                               (Tropic.Step.pow_zero_link Mist.kit K q9 5 rfl) q78 :); have q80 := (@Iff.mpr (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit K 2)) (Tropic.Good Mist.kit false false K) q77 q79 :);
                                               have q81 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit K 2)) q76 q80 :); have q82 := (Tropic.Step.prod_right Mist.kit q4 q6 q7
                                               (@Eq.refl ℝ q7) q81 :); (Mist.Rule.bridge_pn q7 q9 false q44 (Tropic.Step.pow_even Mist.kit K q9 3 rfl) (Tropic.Step.of_zero Mist.kit q7 true q82) :) :);
                                               (Tropic.Lin.finish Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q3)
                                                                                fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit
                                                                                (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h =>
                                                                                Real.log K))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q5 (Real.log q6))
                                                  (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log q9)
                                                  fun h => q10) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) true q10 true
                                                  (Tropic.Pack.spot (Nat.pow 43 12)) (@Tropic.spot_intro _ _ 12 _ 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 6)) 2)))) 2) (Tropic.Pack.plus
                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 5)) 2)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))))
                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 6)) 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))))))) (Tropic.Pack.spot (Nat.pow 43 3)))
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))))))
                                                  (Tropic.Lin.plus _ _ _ _ _ q49 _ q74) 0 (@Tropic.checked _ _ _ 43 rfl rfl) (Mist.Rule.bridge_s q7 q9 false q44 q84) :)
                                             exact Classical.byContradiction q86))

lemma add (ht : PeakBound w R t) (hu : PeakBound w R u) (hK : Enough X w K) :
    PeakBound w (R * K^28) (t + u) := by
  obtain ⟨i,hi⟩ := X.exists_peak w t.base
  obtain ⟨j,hj⟩ := X.exists_peak w u.base
  obtain ⟨l,hl⟩ := X.exists_peak w (t-u).base
  have hc := chart_control ht hu hi hj hK
  have hp := one_le_pow₀ (n := 6) hK.one
  refine ⟨by (set_option backward.isDefEq.respectTransparency false in
              let q2 : ℝ := Tropic.Op.pow Mist.kit K 28
              let q3 : ℝ := Tropic.Op.mul Mist.kit R q2
              let q4 : ℝ := Tropic.Step.one Mist.kit
              let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q3)
              have q6 := Tropic.spot_intro Mist.kit ({ base := 185, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                         (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
                                                         (Real.log q3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h =>
                Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) 2 (Real.log R) 185 rfl rfl
              have q7 := Tropic.spot_intro Mist.kit ({ base := 185, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                         (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
                                                         (Real.log q3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h =>
                Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) 0 (Real.log q2) 185 rfl rfl
              have q8 := Tropic.spot_intro Mist.kit ({ base := 185, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                         (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
                                                         (Real.log q3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h =>
                Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) 3 (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) 185 rfl rfl
              have q9 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
              have q10 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 q9)
              have q11 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) (Real.log q3)
              have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 4 _ 185 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 185 rfl rfl) _ _ q8 q11
              have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 185 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 185 rfl rfl) 1 28 (@Mist.Rule.log_pow K 28)) _ (Tropic.Lin.rzPlus _ _ _ q10 _ q12)
              have q14 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log R)
              have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 8 _ 185 rfl rfl) _ _ q6 _ _ (@Tropic.spot_intro _ _ 7 _ 185 rfl rfl) q14
              have q16 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log K)
              have q17 := Tropic.spot_intro Mist.kit ({ base := 185, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                          (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
                                                          (Real.log q3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h =>
                Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) 9 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)) 185 rfl rfl
              have q18 := Tropic.spot_intro Mist.kit ({ base := 185, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                          (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
                                                          (Real.log q3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h =>
                Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) 1 (Real.log K) 185 rfl rfl
              have q19 := Tropic.spot_intro Mist.kit ({ base := 185, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                          (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
                                                          (Real.log q3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h =>
                Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) 7 (Real.log q4) 185 rfl rfl
              have q20 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q16) 28
              have q21 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q3)
              have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 6 q5 185 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 185 rfl rfl) _ _ q19 q21
              have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q20)
              have q24 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q23)
              have q26 := @Iff.mp (1 ≤ R) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 R)) (Tropic.Op.leSub Mist.kit q4 R) (one ht)
              have q28 := fun (q25 : Tropic.Good Mist.kit false false R) => have q27 := (Mist.Rule.bridge_nn q4 R true q26 (Tropic.Step.of_zero Mist.kit R true q25) :); (Tropic.Step.pos_one _ q27 :)
              have q31 := @Iff.mp (1 ≤ K) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 K)) (Tropic.Op.leSub Mist.kit q4 K) (Enough.one hK)
              have q33 := fun (q29 : Tropic.Good Mist.kit false false q2) => have q30 := (@Iff.mp (Tropic.Good Mist.kit false false q2) (Tropic.Good Mist.kit false false K) (Tropic.Step.pow_zero_link Mist.kit K q2 27 rfl) q29 :);
                have q32 := (Mist.Rule.bridge_nn q4 K true q31 (Tropic.Step.of_zero Mist.kit K true q30) :); (Tropic.Step.pos_one _ q32 :)
              have q34 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit R q2 q3 rfl q28 q33)
              have q35 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) (Real.log q3)) true q34
              have q36 := Tropic.spot_intro Mist.kit ({ base := 185, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                          (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
                                                          (Real.log q3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h =>
                Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) 4 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) (Real.log q3)) 185 rfl rfl
              have q37 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 185 4))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q36 q35)
              have q38 := Mist.Rule.bridge_lr q4 K false q31 (Tropic.Step.pos_one Mist.kit)
              have q39 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 185 9))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q17 q38) 28
              have q40 := Mist.Rule.bridge_lr q4 R false q26 (Tropic.Step.pos_one Mist.kit)
              have q41 := Tropic.spot_intro Mist.kit ({ base := 185, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                          (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2))
                                                          (Real.log q3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h =>
                Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) 8 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log R)) 185 rfl rfl
              have q42 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 185 8))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q41 q40) _ q39
              have q43 := Tropic.Step.of_zero Mist.kit (Real.log q4) false Real.log_one
              have q44 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 185 7)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q19 q43) 28
              have q45 := Tropic.Lin.plus _ _ _ _ _ q37 _ (Tropic.Lin.plus _ _ _ _ _ q44 _ q42)
              have q52 := fun (q50 : ¬Tropic.Good Mist.kit true false R) => have q51 := (Mist.Rule.bridge_nn q4 R true q26 (Tropic.Step.sign_cover _ _ q50) :); (Tropic.Step.pos_one _ q51 :)
              have q53 := Tropic.Step.prod_sign Mist.kit R q2 q3 (@Eq.refl ℝ q3) false false (Classical.byContradiction q52) (Tropic.Step.pow_even Mist.kit K q2 14 rfl)
              have q55 := fun (q49 : Tropic.Good Mist.kit true true q3) => Tropic.Step.prod_nz Mist.kit R q2 q3 rfl q28 q33 (Tropic.Step.sign_zero _ _ q53 q49)
              have q57 := fun (q1 : (¬1 ≤ R * K ^ 28 :)) => have q48 := (fun (q46 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q3)) => have q47 := (@Iff.mpr (1 ≤ R * K ^ 28 :) (Tropic.Good Mist.kit true true
                (Tropic.Op.sub Mist.kit q4 q3)) (Tropic.Op.leSub Mist.kit q4 q3) q46 :); (q1 q47 :) :);
                (Tropic.Lin.finish Mist.kit ({ base := 185, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log R)
                                                 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q2)) (Real.log q3))))
                                                 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                   (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) true q5 true (Tropic.Pack.spot (Nat.pow 185 6)) (@Tropic.spot_intro _ _ 6 _ 185 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 185 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 185 1)) 28))) (Tropic.Pack.plus
                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 185 2)) (Tropic.Pack.spot (Nat.pow 185 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 185 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 185 4)) (Tropic.Pack.spot (Nat.pow 185 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 185 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 185 6)) (Tropic.Pack.spot (Nat.pow 185 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 185 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 185 8)) (Tropic.Pack.spot
                   (Nat.pow 185 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 185 7)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 185 9)) (Tropic.Pack.spot (Nat.pow 185 1))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 185 7)))) 28)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 185 4)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 185 7)) 28) (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 185 8))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 185 9))) 28)))) q45 0 (@Tropic.checked _ _ _ 185 rfl rfl) (Mist.Rule.bridge_s q4 q3 false q48 q55) :)
              exact Classical.byContradiction q57), fun {k} hk k' => ?_⟩
  exact (hc k' l).ratio (hc k l) ht.pos hp hp (chart_lower hi hj hk hl hK)
    (chart_div hk.ne k') (aff_cc_le hk k') (by (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q3 := World.loss w 2
                                                let q5 : ℝ := Tropic.Op.pow Mist.kit q3 2
                                                let q6 : ℝ := Tropic.Op.mul Mist.kit q5 (Tropic.Op.pow Mist.kit K 6)
                                                let q7 : ℝ := Tropic.Op.mul Mist.kit q6 (Tropic.Op.pow Mist.kit K 6)
                                                let q8 : ℝ := Tropic.Op.pow Mist.kit q7 2
                                                let q9 : ℝ := Tropic.Op.mul Mist.kit R q8
                                                let q10 : ℝ := Tropic.Op.pow Mist.kit K 28
                                                let q11 : ℝ := Tropic.Op.mul Mist.kit R q10
                                                have q15 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) R
                                                have q17 := fun (q14 : ¬Tropic.Good Mist.kit true false R) => @Iff.mp (0 < R) (¬Tropic.Good Mist.kit true true R) q15 (pos ht) (Tropic.Step.sign_cover _ _ q14)
                                                have q18 := Tropic.Step.prod_sign Mist.kit R q10 q11 (@Eq.refl ℝ q11) false false (Classical.byContradiction q17) (Tropic.Step.pow_even Mist.kit K q10 14 rfl)
                                                have q19 := Tropic.Step.pow_zero_link Mist.kit q7 q8 1 (@Eq.refl ℝ q8)
                                                have q20 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
                                                let q24 := Real.log q6
                                                let q25 := Real.log q9
                                                let q26 : ℝ := Tropic.Op.sub Mist.kit q25 (Real.log q11)
                                                have q27 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                            Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                            (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                            (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 0
                                                  (Real.log q5) 129 rfl rfl
                                                have q28 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                            Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                            (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                            (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 1
                                                  (Real.log q3) 129 rfl rfl
                                                have q29 := Tropic.Lin.rscale _ _ _ _ q27 _ _ q28 _ _ (Mist.Rule.log_pow q3 2)
                                                have q30 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) 2
                                                have q31 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                            Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                            (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                            (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 2 (Real.log
                                                  (Tropic.Op.pow Mist.kit K 6)) 129 rfl rfl
                                                have q32 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                            Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                            (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                            (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 3
                                                  (Real.log K) 129 rfl rfl
                                                have q33 := Tropic.Lin.rscale _ _ _ _ q31 _ _ q32 _ _ (Mist.Rule.log_pow K 6)
                                                have q34 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q33) 4
                                                have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ _ _ _ q27 _ _ q31 _ _ (@Tropic.spot_intro _ _ 4 _ 129 rfl rfl) rfl) 2)
                                                have q36 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                            Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                            (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                            (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 5
                                                  (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) 129 rfl rfl
                                                have q37 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                            Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                            (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                            (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 6 q24 129 rfl rfl
                                                have q38 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                            Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                            (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                            (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 4
                                                  (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) 129 rfl rfl
                                                have q39 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24
                                                have q40 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q36 _ _ q37 _ _ q38 q39)
                                                have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q40 2) _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ _ q24 _ q37 _ _ q31 _ _ (@Tropic.spot_intro _ _ 7 _ 129 rfl rfl) rfl) 2)
                                                have q42 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                            Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                            (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                            (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 8
                                                  (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) 129 rfl rfl
                                                have q43 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                            Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                            (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                            (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 9
                                                  (Real.log q7) 129 rfl rfl
                                                have q44 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                            Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                            (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                            (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 7
                                                  (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) 129 rfl rfl
                                                have q45 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)
                                                have q46 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q42 _ _ q43 _ _ q44 q45)
                                                have q47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q46 2) _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 10 _ 129 rfl rfl) _ _ q43 1 2
                                                  (@Mist.Rule.log_pow q7 2)))
                                                have q48 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q35) _ (Tropic.Lin.rzPlus _ _ _ q41 _ q47)
                                                have q49 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                            Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                            (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                            (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 13
                                                  (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) 129 rfl rfl
                                                have q50 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                            Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                            (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                            (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 14 q25 129 rfl rfl
                                                have q51 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                            Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                            (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                            (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 12
                                                  (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) 129 rfl rfl
                                                have q52 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25
                                                have q53 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q49 _ _ q50 _ _ q51 q52)
                                                have q54 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 15 _ 129 rfl rfl) _ _ q32 _ _ (Mist.Rule.log_pow K 28)
                                                have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 11 _ 129 rfl rfl) _ _ (@Tropic.spot_intro _ _ 10 _ 129 rfl rfl) _ _
                                                  (@Tropic.spot_intro _ _ 12 _ 129 rfl rfl) rfl) _ (Tropic.Lin.rzPlus _ _ _ q53 _ q54)
                                                have q56 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                            Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                            (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                            (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 11
                                                  (Real.log R) 129 rfl rfl
                                                have q57 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                            Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                            (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                            (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 15
                                                  (Real.log q10) 129 rfl rfl
                                                have q58 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                            Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                            Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                            (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                            (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 16
                                                  (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) 129 rfl rfl
                                                have q59 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                have q60 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q56 _ _ q57 _ _ q58 q59)
                                                have q61 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) (Real.log q11)
                                                have q62 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 17 _ 129 rfl rfl) _ _ (@Tropic.spot_intro _ _ 18 _ 129 rfl rfl) _ _ q58 q61
                                                have q63 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 19 q26 129 rfl rfl) _ _ (@Tropic.spot_intro _ _ 18 _ 129 rfl rfl) _ _ q50 (Tropic.Op.subRow Mist.kit q25 (Real.log q11))
                                                have q64 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log K)
                                                have q65 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 20 _ 129 rfl rfl) _ _ q32 _ _ q28 q64
                                                have q66 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q63) _ (Tropic.Lin.rzTimes _ _ _ q65 4)
                                                have q67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q60 _ q62) _ q66
                                                have q68 := Tropic.Lin.rzPlus _ _ _ q48 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q67)
                                                have q85 := fun (q83 : Tropic.Good Mist.kit false false R) => @Iff.mp (0 < R) (¬Tropic.Good Mist.kit true true R) q15 (pos ht) (Tropic.Step.of_zero Mist.kit R true q83)
                                                have q92 := Tropic.Step.pow_zero_link Mist.kit K (Tropic.Op.pow Mist.kit K 6) 5 rfl
                                                have q102 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                             Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                             Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                             Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                             (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                             (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 17
                                                  (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) (Real.log q11)) 129 rfl rfl
                                                have q103 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 K)) (Tropic.Op.leSub Mist.kit q3 K) (Enough.loss hK)
                                                have q104 := Tropic.spot_intro Mist.kit ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                             Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h =>
                                                                                             Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                             Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24) (Tropic.fork Mist.kit 7
                                                                                             (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                                                             (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14
                                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8))
                                                  (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q10) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) 20
                                                  (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) 129 rfl rfl
                                                have q120 := fun (q118 : ¬Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q118)
                                                have q128 := fun (q1 : (¬R * (q3 ^ 2 * K ^ 6 * K ^ 6) ^ 2 ≤ R * K ^ 28 :)) => have q13 := (fun (q4 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q11)) => have q12 := (@Iff.mpr _
                                                  (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q11)) (Tropic.Op.leSub Mist.kit q9 q11) q4 :); (q1 q12 :) :); have q73 := (fun (q69 : Tropic.Good Mist.kit false false q6) =>
                                                  have q70 := (Tropic.Step.prod_left Mist.kit q6 (Tropic.Op.pow Mist.kit K 6) q7 (@Eq.refl ℝ q7) q69 :); have q71 := (@Iff.mpr (Tropic.Good Mist.kit false false q8)
                                                  (Tropic.Good Mist.kit false false q7) q19 q70 :); have q72 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Classical.byContradiction q17) (Tropic.Step.of_zero Mist.kit q8 true q71) :);
                                                  (Mist.Rule.bridge_pn q9 q11 false q13 q18 q72 :) :); have q74 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log
                                                  (Tropic.Op.pow Mist.kit K 6))) q24) false (Mist.Rule.log_mul _ _ _ rfl q73) :); have q75 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 129 5))
                                                  (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q36 q74) 2 :); have q79 := (fun (q76 : Tropic.Good Mist.kit false false q7) => have q77 := (@Iff.mpr (Tropic.Good Mist.kit false false q8)
                                                  (Tropic.Good Mist.kit false false q7) q19 q76 :); have q78 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Classical.byContradiction q17) (Tropic.Step.of_zero Mist.kit q8 true q77) :);
                                                  (Mist.Rule.bridge_pn q9 q11 false q13 q18 q78 :) :); have q80 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6)))
                                                  (Real.log q7)) false (Mist.Rule.log_mul _ _ _ rfl q79) :); have q81 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 129 8)) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q42 q80) 2 :);
                                                  have q82 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q68) _ (Tropic.Lin.plus _ _ _ _ _ q75 _ q81) :); have q88 := (fun (q86 : Tropic.Good Mist.kit false false q8) =>
                                                  have q87 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Classical.byContradiction q17) (Tropic.Step.of_zero Mist.kit q8 true q86) :); (Mist.Rule.bridge_pn q9 q11 false q13 q18 q87 :) :);
                                                  have q89 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit R q8 q9 rfl q85 q88) :); have q90 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                  (Real.log R) (Real.log q8)) q25) false q89 :); have q99 := (fun (q91 : Tropic.Good Mist.kit false false q10) => have q93 := (@Iff.mp (Tropic.Good Mist.kit false false q10)
                                                  (Tropic.Good Mist.kit false false K) (Tropic.Step.pow_zero_link Mist.kit K q10 27 rfl) q91 :); have q94 := (@Iff.mpr (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit K 6))
                                                  (Tropic.Good Mist.kit false false K) q92 q93 :); have q95 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl ℝ q6) q94 :); have q96 := (Tropic.Step.prod_left Mist.kit q6
                                                  (Tropic.Op.pow Mist.kit K 6) q7 (@Eq.refl ℝ q7) q95 :); have q97 := (@Iff.mpr (Tropic.Good Mist.kit false false q8) (Tropic.Good Mist.kit false false q7) q19 q96 :);
                                                  have q98 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Classical.byContradiction q17) (Tropic.Step.of_zero Mist.kit q8 true q97) :); (Mist.Rule.bridge_pn q9 q11 false q13 q18 q98 :) :);
                                                  have q100 := (Tropic.Step.prod_nz Mist.kit R q10 q11 rfl q85 q99 :); have q101 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10))
                                                  (Real.log q11)) true (Mist.Rule.log_mul _ _ _ rfl q100) :); have q111 := (fun (q109 : Tropic.Good Mist.kit true true q11) => Tropic.Step.prod_nz Mist.kit R q10 q11 rfl q85 q99
                                                  (Tropic.Step.sign_zero _ _ q18 q109) :); have q113 := (fun (q23 : ¬Tropic.Good Mist.kit true true q3) => have q105 := (Tropic.Lin.ofGood _ _ true q26 true _ _ q104
                                                  (Mist.Rule.bridge_lr q3 K false q103 q23) :); have q106 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 20))) q105 4 :); have q107 := (Tropic.Lin.plus _ _ _ _
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 17))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q102 q101) _ q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 129 13))
                                                  (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q49 q90) _ q107 :); (Tropic.Lin.finish Mist.kit
                                                  ({ base := 129, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2
                                                       (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6)))))
                                                       (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q24) fun h => q24)
                                                       (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                                                       (Tropic.Op.add Mist.kit q24 (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q7)) fun h => Real.log q7)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10
                                                  (fun h => Real.log q8) fun h => Real.log R) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log R) (Real.log q8)) q25) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h => Real.log q10) (Tropic.fork Mist.kit 16 (fun h =>
                                                  Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q10)) (Real.log q11))) (Tropic.fork Mist.kit 18 (fun h =>
                                                  Real.log q11) (Tropic.fork Mist.kit 19 (fun h => q26) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K))))) }) true q26 true (Tropic.Pack.spot (Nat.pow 129 19))
                                                  (@Tropic.spot_intro _ _ 19 _ 129 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 129 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 129 1)) 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.times
                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 129 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 129 3)) 6)))) 4)
                                                  (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 129 0)) (Tropic.Pack.spot (Nat.pow 129 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 4)))) 2)))
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 129 5)) (Tropic.Pack.spot (Nat.pow 129 6)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 4))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 129 6)) (Tropic.Pack.spot (Nat.pow 129 2)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 7)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 129 8))
                                                  (Tropic.Pack.spot (Nat.pow 129 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 7))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 129 10)) 1)
                                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 129 9)) 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 129 11))
                                                  (Tropic.Pack.spot (Nat.pow 129 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 129 13)) (Tropic.Pack.spot (Nat.pow 129 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 12))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 129 15)) 1)
                                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 129 3)) 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 129 11)) (Tropic.Pack.spot (Nat.pow 129 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 129 17))
                                                  (Tropic.Pack.spot (Nat.pow 129 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 129 19)) (Tropic.Pack.spot (Nat.pow 129 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 14))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 129 20)) (Tropic.Pack.spot (Nat.pow 129 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 1)))) 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 129 5)) 2)
                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 129 8)) 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 129 13)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 17)))
                                                  (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 129 20))) 4)))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q108) 0 (@Tropic.checked _ _ _ 129 rfl rfl)
                                                  (Mist.Rule.bridge_s q9 q11 false q13 q111) :) :); have q115 := (fun (q21 : q3 = 2 ∧ ¬Mist.Ultra (World.v w)) => have q22 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false
                                                  (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left q21) :); (Mist.Rule.bridge_np q3 (Mist.Rule.nat 2) false
                                                  (Tropic.Step.of_zero _ _ false q22) (Mist.Rule.pos_nat 0) (Classical.byContradiction q113) :) :); have q116 := (And.left (Tropic.Op.orElim _ _ (World.loss_cases w 2) q115) :);
                                                  have q117 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) q20 q116 :); have q121 := (Mist.Rule.bridge_nn q3
                                                  (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero _ _ false q117) (Classical.byContradiction q120) :); have q122 := (Tropic.Step.sign_zero Mist.kit q3 q121
                                                  (Classical.byContradiction q113) :); have q123 := (@Iff.mpr (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false q3)
                                                  (Tropic.Step.pow_zero_link Mist.kit q3 q5 1 rfl) q122 :); have q124 := (Tropic.Step.prod_left Mist.kit q5 (Tropic.Op.pow Mist.kit K 6) q6 (@Eq.refl ℝ q6) q123 :);
                                                  have q125 := (Tropic.Step.prod_left Mist.kit q6 (Tropic.Op.pow Mist.kit K 6) q7 (@Eq.refl ℝ q7) q124 :); have q126 := (@Iff.mpr (Tropic.Good Mist.kit false false q8)
                                                  (Tropic.Good Mist.kit false false q7) q19 q125 :); have q127 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Classical.byContradiction q17) (Tropic.Step.of_zero Mist.kit q8 true q126) :);
                                                  (Mist.Rule.bridge_pn q9 q11 false q13 q18 q127 :)
                                                exact Classical.byContradiction q128))

end SAV.MX.PeakBound
