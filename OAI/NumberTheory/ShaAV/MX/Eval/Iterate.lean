-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.MX.Eval.Add

/-!
# Iterated doubling of a bounded arc

The radius loss is linear in the number of steps (on a log scale);
the cost of bounding the reciprocal transition grows like the degree.
-/

public section

namespace SAV.MX.PeakBound

open OAI.NumberTheory.RankCircuits EC

variable [MetricKit] {X : AV} [X.Standard] [X.Algebraic]
variable {σ : Type*} {t : X.Arc σ} {w : World} {R K : ℝ} {i j : X.ι}

private lemma dup_lower (hi : X.Peak w t.base i)
    (hj : X.Peak w ((2 : ℕ) • t).base j) (hK : Enough X w K) :
    (K^5)⁻¹ ≤ w.v (MvPowerSeries.constantCoeff (transition t i j 1)) := by
  rw [PV.Inf.base_nsmul] at hj
  rw [transition, pow_one, pow_one, pow_one, ← series_inverse, ← Aug.res_series]
  simp only [map_mul, map_pow, Aug.res_inverse, PV.Inf.reduce, PV.Inf.res_normer,
    PV.Inf.base_nsmul]
  have he := X.weight_normer_nat w 2 t.base
  norm_num at he
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := X.coord t.base i
   let q3 := DFunLike.coe (World.v w) q2⁻¹
   let q4 := DFunLike.coe (World.v w) (AV.normer X 2 t.base)
   let q5 := 2 • t.base
   let q6 := DFunLike.coe (World.v w) (X.coord q5 j)
   let q7 : ℝ := Tropic.Op.inv Mist.kit (Tropic.Op.pow Mist.kit K 5)
   let q8 : ℝ := Tropic.Op.pow Mist.kit q3 4
   let q9 := Real.log q4
   let q10 : ℝ := Tropic.Op.mul Mist.kit q4 q6
   let q11 := Real.log q10
   let q12 : ℝ := Tropic.Op.mul Mist.kit q8 q10
   let q13 := Real.log q12
   let q14 : ℝ := Tropic.Op.sub Mist.kit (Real.log q7) q13
   let q15 := PV.size X.toPV w t.base
   let q16 := PV.size X.toPV w q5
   let q17 := (AV.slack X).toFun w
   let q18 := AV.weight X w t.base
   let q19 : ℝ := Tropic.Op.mul Mist.kit q4 (Tropic.Op.pow Mist.kit q18 4)
   let q20 := AV.weight X w q5
   let q21 : ℝ := Tropic.Op.mul Mist.kit q18 q15
   let q22 : ℝ := Tropic.Op.inv Mist.kit q17
   let q23 : ℝ := Tropic.Op.mul Mist.kit q20 q16
   have q24 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 2 (Real.log q7) 159 rfl rfl
   have q25 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 0 (Real.log (Tropic.Op.pow Mist.kit K 5)) 159 rfl rfl
   have q26 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 3 (Tropic.Step.zero Mist.kit) 159 rfl rfl
   have q27 := Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ q26 (Mist.Rule.log_inv (Tropic.Op.pow Mist.kit K 5))
   have q28 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 4 (Real.log q8) 159 rfl rfl
   have q29 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 5 (Real.log q3) 159 rfl rfl
   have q30 := Tropic.Lin.rscale _ _ _ _ q28 _ _ q29 _ _ (Mist.Rule.log_pow q3 4)
   have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ q30
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 159 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 159 rfl rfl) 1 5 (@Mist.Rule.log_pow K 5)) _ q31
   have q33 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) 159 rfl rfl
   have q34 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 10 q11 159 rfl rfl
   have q35 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 8 (Tropic.Op.add Mist.kit q9 (Real.log q6)) 159 rfl rfl
   have q36 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11
   have q37 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ q28 q11 _ q34 _ _ (@Tropic.spot_intro _ _ 11 _ 159 rfl rfl) rfl)
   have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q33 _ _ q34 _ _ q35 q36) _ q37
   have q39 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 6 q9 159 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 159 rfl rfl) _ _ q35 rfl
   have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q39) _ q38
   have q41 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 15 (Real.log (DFunLike.coe (World.v w) q2)) 159 rfl rfl
   have q42 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 16 (Real.log q15) 159 rfl rfl
   have q43 := Tropic.Lin.req _ _ _ _ q41 _ _ q42 (Mist.Rule.eq_log _ _ (PV.Peak.eq hi))
   have q44 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q43) 4
   have q45 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 14 q14 159 rfl rfl) _ _ (@Tropic.spot_intro _ _ 13 q13 159 rfl rfl) _ _ q24 (Tropic.Op.subRow Mist.kit (Real.log q7) q13)
   have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q45) _ q44
   have q47 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 12 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13) 159 rfl rfl
   have q48 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 13 q13 159 rfl rfl
   have q49 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 11 (Tropic.Op.add Mist.kit (Real.log q8) q11) 159 rfl rfl
   have q50 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13
   have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q47 _ _ q48 _ _ q49 q50) _ q46
   have q52 := Tropic.Op.subRow Mist.kit (Real.log q17) (Real.log K)
   have q53 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 18 (Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) 159 rfl rfl
   have q54 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 1 (Real.log K) 159 rfl rfl
   have q55 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 19 (Real.log q17) 159 rfl rfl
   have q56 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q53 _ _ q54 _ _ q55 q52) 5
   have q57 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 20 (Real.log (Tropic.Op.pow Mist.kit q18 4)) 159 rfl rfl
   have q58 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 21 (Real.log q18) 159 rfl rfl
   have q59 := Tropic.Lin.rscale _ _ _ _ q57 _ _ q58 _ _ (Mist.Rule.log_pow q18 4)
   have q60 := Tropic.Lin.rzPlus _ _ _ q56 _ (Tropic.Lin.rzNeg _ _ _ q59)
   have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ _ 7 _ 159 rfl rfl) _ _ (@Tropic.spot_intro _ _ 17 _ 159 rfl rfl) (@Mist.Rule.eq_log q6 q16 (@PV.Peak.eq _ w q5 j hj))) _ q60
   have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q32 _ q40) _ (Tropic.Lin.rzPlus _ _ _ q51 _ q61)
   have q63 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 23 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) 159 rfl rfl
   have q64 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 24 (Real.log q19) 159 rfl rfl
   have q65 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 22 (Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) 159 rfl rfl
   have q66 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)
   have q67 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q63 _ _ q64 _ _ q65 q66)
   have q68 := Tropic.Lin.req _ _ _ _ q64 _ _ (@Tropic.spot_intro _ _ 25 _ 159 rfl rfl) (Mist.Rule.eq_log _ _ he)
   have q69 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 6 q9 159 rfl rfl) _ _ q57 _ _ q65 rfl
   have q70 := Tropic.Lin.rzPlus _ _ _ q69 _ (Tropic.Lin.rzPlus _ _ _ q67 _ q68)
   have q71 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ q58 _ _ q42 _ _ (@Tropic.spot_intro _ _ 26 _ 159 rfl rfl) rfl)) 4
   have q72 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 27 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) 159 rfl rfl
   have q73 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 28 (Real.log q21) 159 rfl rfl
   have q74 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 26 (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) 159 rfl rfl
   have q75 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)
   have q76 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q72 _ _ q73 _ _ q74 q75) 4
   have q77 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 29 (Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) 159 rfl rfl
   have q78 := Tropic.Op.subRow Mist.kit (Real.log q21) (Real.log q17)
   have q79 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q77 _ _ q55 _ _ q73 q78) 4
   have q80 := Tropic.Lin.rzPlus _ _ _ q71 _ (Tropic.Lin.rzPlus _ _ _ q76 _ q79)
   have q81 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 25 (Real.log q20) 159 rfl rfl
   have q82 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 17 (Real.log q16) 159 rfl rfl
   have q83 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 31 (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) 159 rfl rfl
   have q84 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16))
   have q85 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 32 _ 159 rfl rfl) _ _ (@Tropic.spot_intro _ _ 33 _ 159 rfl rfl) _ _ q83 (@Tropic.Op.subRow _ _ _))
   have q86 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q81 _ _ q82 _ _ q83 q84) _ q85
   have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 30 _ 159 rfl rfl) _ _ q55 _ _ q26 (@Mist.Rule.log_inv q17)) _ q86
   have q88 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.req _ _ _ _ q29 _ _ (@Tropic.spot_intro _ _ 35 _ 159 rfl rfl) (@Mist.Rule.eq_log q3 _ (@Mist.Abs.inv _ _ _ q2))) 4
   have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 35 _ 159 rfl rfl) _ _ q41 _ _ q26 (@Mist.Rule.log_inv _)) 4) _ q88
   have q90 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 34 (Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) 159 rfl rfl
   have q91 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 33 (Real.log q23) 159 rfl rfl
   have q92 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                               Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                               (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                               fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 30 (Real.log q22) 159 rfl rfl
   have q93 := Tropic.Op.subRow Mist.kit (Real.log q22) (Real.log q23)
   have q94 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q90 _ _ q91 _ _ q92 q93) _ q89
   have q95 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q70 _ q80) _ (Tropic.Lin.rzPlus _ _ _ q87 _ q94)
   have q96 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q95)
   have q97 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q98 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 159 3)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q26 q97) 4
   have q100 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q20
   have q104 := fun (q99 : Tropic.Good Mist.kit false false q4) => have q101 := (Tropic.Step.prod_left Mist.kit q4 (Tropic.Op.pow Mist.kit q18 4) q19 rfl q99 :); have q102 := (@Iff.mp (Tropic.Good Mist.kit true true q19)
     (Tropic.Good Mist.kit true true q20) (Mist.Rule.eq_sign _ _ true he) (Tropic.Step.of_zero Mist.kit q19 true q101) :); (@Iff.mp (0 < q20) (¬Tropic.Good Mist.kit true true q20) q100 (@AV.weight_pos qi1 _ qi2 qi3 w q5) q102 :)
   have q107 := Tropic.Step.pow_zero_link Mist.kit q18 (Tropic.Op.pow Mist.kit q18 4) 3 rfl
   have q112 := fun (q106 : Tropic.Good Mist.kit false false q18) => have q108 := (@Iff.mpr (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit q18 4)) (Tropic.Good Mist.kit false false q18) q107 q106 :);
     have q109 := (Tropic.Step.prod_right _ q4 _ q19 (@Eq.refl ℝ q19) q108 :); have q110 := (@Iff.mp (Tropic.Good Mist.kit true true q19) (Tropic.Good Mist.kit true true q20) (Mist.Rule.eq_sign _ _ true he)
     (Tropic.Step.of_zero Mist.kit q19 true q109) :); (@Iff.mp (0 < q20) (¬Tropic.Good Mist.kit true true q20) q100 (@AV.weight_pos qi1 _ qi2 qi3 w q5) q110 :)
   have q114 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q15
   have q115 := @Iff.mp (1 ≤ q15) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q15)) q114 (PV.one_le_size X.toPV w t.base)
   have q117 := fun (q113 : Tropic.Good Mist.kit false false q15) => have q116 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q15 true q115 (Tropic.Step.of_zero Mist.kit q15 true q113) :); (Tropic.Step.pos_one _ q116 :)
   have q119 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q18
   have q121 := fun (q118 : ¬Tropic.Good Mist.kit true false q18) => @Iff.mp (0 < q18) (¬Tropic.Good Mist.kit true true q18) q119 (@AV.weight_pos qi1 _ qi2 qi3 w t.base) (Tropic.Step.sign_cover _ _ q118)
   have q122 := @Mist.Abs.basic ℂ Complex.instField (World.v w) q2
   have q123 := @Iff.mp (Tropic.Good Mist.kit true false (DFunLike.coe (World.v w) q2)) (Tropic.Good Mist.kit true false q15) (Mist.Rule.eq_sign _ _ false (PV.Peak.eq hi)) (And.left q122)
   have q124 := Tropic.Step.prod_sign _ _ _ q21 (@Eq.refl ℝ q21) _ _ (Classical.byContradiction q121) q123
   have q125 := Tropic.Step.inv_good Mist.kit q17 q22 rfl true true
   have q129 := fun (q126 : ¬Tropic.Good Mist.kit true false q19) => have q127 := (@Iff.mp (Tropic.Good Mist.kit true true q19) (Tropic.Good Mist.kit true true q20) (Mist.Rule.eq_sign _ _ true he) (Tropic.Step.sign_cover _ _ q126) :);
     (@Iff.mp (0 < q20) (¬Tropic.Good Mist.kit true true q20) q100 (@AV.weight_pos qi1 _ qi2 qi3 w q5) q127 :)
   have q130 := @Iff.mp (Tropic.Good Mist.kit true false q19) (Tropic.Good Mist.kit true false q20) (Mist.Rule.eq_sign _ _ false he) (Classical.byContradiction q129)
   have q133 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q22 q23)) (Tropic.Op.leSub Mist.kit q22 q23) (@AV.weight_lower qi1 _ qi2 qi3 w q5)
   have q135 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q21 q17)) (Tropic.Op.leSub Mist.kit q21 q17) (@AV.weight_upper qi1 _ qi2 qi3 w t.base)
   have q138 := fun (q105 : Tropic.Good Mist.kit false false q6) => have q131 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true (PV.Peak.eq hj))
     (Tropic.Step.of_zero Mist.kit q6 true q105) :); have q132 := (Tropic.Step.prod_sign _ _ _ q23 (@Eq.refl ℝ q23) _ _ q130 q131 :); have q134 := (Iff.mp q125 (Mist.Rule.bridge_nn q22 q23 true q133 q132) :);
     have q136 := (Tropic.Step.sign_zero _ _ q124 (Mist.Rule.bridge_nn q21 q17 true q135 q134) :); (Tropic.Step.prod_nz Mist.kit q18 q15 q21 rfl q112 q117 q136 :)
   have q139 := Tropic.Step.prod_nz Mist.kit q4 q6 q10 rfl q104 q138
   have q140 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) true (Mist.Rule.log_mul _ _ _ rfl q139)
   have q143 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.inv ℂ Complex.instField (World.v w) q2)
   have q148 := fun (q141 : Tropic.Good Mist.kit false false q8) => have q142 := (@Iff.mp (Tropic.Good Mist.kit false false q8) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q8 3 rfl) q141 :);
     have q144 := (@Iff.mp (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))) q143 (Tropic.Step.of_zero Mist.kit q3 true q142) :); have q145 := (Iff.mp
     (@Tropic.Step.inv_good _ _ _ rfl _ _) q144 :); have q146 := (@Iff.mp (Tropic.Good Mist.kit true true (DFunLike.coe (World.v w) q2)) (Tropic.Good Mist.kit true true q15) (Mist.Rule.eq_sign _ _ true (PV.Peak.eq hi)) q145 :);
     have q147 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q15 true q115 q146 :); (Tropic.Step.pos_one _ q147 :)
   have q149 := Tropic.Step.prod_nz Mist.kit q8 q10 q12 (@Eq.refl ℝ q12) q148 q139
   have q150 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13) true (Mist.Rule.log_mul _ _ _ rfl q149)
   have q154 := fun (q151 : Tropic.Good Mist.kit true true q17) => have q152 := (Tropic.Step.sign_zero _ _ q124 (Mist.Rule.bridge_nn q21 q17 true q135 q151) :); (Tropic.Step.prod_nz Mist.kit q18 q15 q21 rfl q112 q117 q152 :)
   have q155 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q17 K)) (Tropic.Op.leSub Mist.kit q17 K) (Enough.slack hK)
   have q156 := Tropic.Lin.ofGood _ _ true q14 true _ _ q53 (Mist.Rule.bridge_lr q17 K false q155 q154)
   have q157 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 18))) q156 5
   have q158 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 12))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q47 q150) _ q157
   have q159 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 9))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q33 q140) _ q158
   have q160 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q96 _ q98) _ q159
   have q164 := fun (q161 : Tropic.Good Mist.kit false false q19) => have q162 := (@Iff.mp (Tropic.Good Mist.kit true true q19) (Tropic.Good Mist.kit true true q20) (Mist.Rule.eq_sign _ _ true he)
     (Tropic.Step.of_zero Mist.kit q19 true q161) :); (@Iff.mp (0 < q20) (¬Tropic.Good Mist.kit true true q20) q100 (@AV.weight_pos qi1 _ qi2 qi3 w q5) q162 :)
   have q165 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) false (Mist.Rule.log_mul _ _ _ rfl q164)
   have q166 := Tropic.Step.prod_nz Mist.kit q18 q15 q21 rfl q112 q117
   have q167 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) true (Mist.Rule.log_mul _ _ _ rfl q166)
   have q168 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 27))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q72 q167) 4
   have q169 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 159 23)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q63 q165) _ q168
   have q172 := fun (q170 : Tropic.Good Mist.kit true true q21) => Tropic.Step.prod_nz Mist.kit q18 q15 q21 rfl q112 q117 (Tropic.Step.sign_zero _ _ q124 q170)
   have q173 := Tropic.Lin.ofGood _ _ true q14 true _ _ q77 (Mist.Rule.bridge_lr q21 q17 false q135 q172)
   have q174 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 29))) q173 4
   have q177 := fun (q175 : Tropic.Good Mist.kit false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good Mist.kit true true q20) q100 (@AV.weight_pos qi1 _ qi2 qi3 w q5) (Tropic.Step.of_zero Mist.kit q20 true q175)
   have q183 := fun (q178 : Tropic.Good Mist.kit false false q16) => have q179 := (Tropic.Step.prod_sign _ _ _ q23 rfl _ _ q130 (Tropic.Step.of_zero Mist.kit q16 true q178) :); have q180 := (Iff.mp q125
     (Mist.Rule.bridge_nn q22 q23 true q133 q179) :); have q181 := (Tropic.Step.sign_zero _ _ q124 (Mist.Rule.bridge_nn q21 q17 true q135 q180) :); (Tropic.Step.prod_nz Mist.kit q18 q15 q21 rfl q112 q117 q181 :)
   have q184 := Tropic.Step.prod_nz Mist.kit q20 q16 q23 rfl q177 q183
   have q185 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) false (Mist.Rule.log_mul _ _ _ rfl q184)
   have q186 := Tropic.spot_intro Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                                fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h =>
                                                Real.log q3) (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h =>
                                                Tropic.Op.add Mist.kit (Real.log q8) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13)
                                                fun h => q14) (Tropic.fork Mist.kit 15 (fun h => Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26
     (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4))
     fun h => Real.log q18)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log
     (Tropic.Op.pow Mist.kit q18 4))) (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)))))
     (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29
     (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log
     (Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2))))))) }) 32 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) (Real.log q23)) 159 rfl rfl
   have q190 := fun (q187 : Tropic.Good Mist.kit true true q22) => have q188 := (Mist.Rule.bridge_nn q21 q17 true q135 (@Iff.mp _ _ q125 q187) :);
     (Tropic.Step.prod_nz Mist.kit q18 q15 q21 rfl q112 q117 (Tropic.Step.sign_zero _ _ q124 q188) :)
   have q191 := Tropic.Lin.ofGood _ _ true q14 true _ _ q90 (Mist.Rule.bridge_lr q22 q23 false q133 q190)
   have q192 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 159 32)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q186 q185) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 34))) q191
   have q193 := Tropic.Lin.plus _ _ _ _ _ q169 _ (Tropic.Lin.plus _ _ _ _ _ q174 _ q192)
   have q198 := Tropic.Step.prod_sign Mist.kit q4 q6 q10 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q199 := Tropic.Step.prod_sign _ _ _ _ rfl false false (Tropic.Step.pow_even Mist.kit q3 q8 2 rfl) q198
   have q201 := fun (q197 : Tropic.Good Mist.kit true true q12) => Tropic.Step.prod_nz Mist.kit q8 q10 q12 (@Eq.refl ℝ q12) q148 q139 (Tropic.Step.sign_zero _ _ q199 q197)
   have q203 := fun (q1 : (¬(K ^ 5)⁻¹ ≤ q3 ^ 4 * (q4 * q6) :)) => have q196 := (fun (q194 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q12)) => have q195 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
     (Tropic.Op.sub Mist.kit q7 q12)) (Tropic.Op.leSub Mist.kit q7 q12) q194 :); (q1 q195 :) :);
     (Tropic.Lin.finish Mist.kit ({ base := 159, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5)) fun h =>
                                      Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q7) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h => Real.log q3)
                                      (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit q9 (Real.log q6))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10
                                      (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q6)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q8) q11)
                                      fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q11) q13)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q13) fun h => q14) (Tropic.fork Mist.kit 15 (fun h =>
                                      Real.log (DFunLike.coe (World.v w) q2)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) fun h => Real.log q16))))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19
        (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log K)) fun h => Real.log q17) (Tropic.fork Mist.kit 20 (fun h => Real.log (Tropic.Op.pow Mist.kit q18 4)) fun h => Real.log q18))
        (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.pow Mist.kit q18 4)))
        (Real.log q19)) (Tropic.fork Mist.kit 24 (fun h => Real.log q19) (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15))))) (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28
        (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q15)) (Real.log q21)) fun h => Real.log q21) (Tropic.fork Mist.kit 29 (fun h => Tropic.Op.sub Mist.kit (Real.log q21)
        (Real.log q17)) fun h => Real.log q22)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q20)
        (Real.log q16)) (Real.log q23)) (Tropic.fork Mist.kit 33 (fun h => Real.log q23) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q23)) fun h => Real.log (Tropic.Op.inv Mist.kit (DFunLike.coe
        (World.v w) q2))))))) }) true q14 true (Tropic.Pack.spot (Nat.pow 159 14)) (@Tropic.spot_intro _ _ 14 _ 159 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 1)) 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 2)) (Tropic.Pack.spot (Nat.pow 159 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 4)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 5)) 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 6)) (Tropic.Pack.spot (Nat.pow 159 7)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 9)) (Tropic.Pack.spot (Nat.pow 159 10))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 159 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 4)) (Tropic.Pack.spot (Nat.pow 159 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 11)))))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 12)) (Tropic.Pack.spot (Nat.pow 159 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 11)))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 14)) (Tropic.Pack.spot (Nat.pow 159 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 2))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 159 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 16))))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 17))))
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 18)) (Tropic.Pack.spot (Nat.pow 159 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 19)))) 5) (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 159 21)) 4)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 6)) (Tropic.Pack.spot (Nat.pow 159 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 159 23)) (Tropic.Pack.spot (Nat.pow 159 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 22))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 24)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 159 25)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 21)) (Tropic.Pack.spot (Nat.pow 159 16))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 159 26))))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 27)) (Tropic.Pack.spot (Nat.pow 159 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 26)))) 4)
        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 29)) (Tropic.Pack.spot (Nat.pow 159 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 28)))) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 30)) (Tropic.Pack.spot (Nat.pow 159 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 159 25)) (Tropic.Pack.spot (Nat.pow 159 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 31)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 32))
        (Tropic.Pack.spot (Nat.pow 159 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 31))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 34)) (Tropic.Pack.spot (Nat.pow 159 33)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 30)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 35)) (Tropic.Pack.spot (Nat.pow 159 15))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 159 3)))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 35)))) 4)))))) (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 159 3)) 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 12))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 159 18))) 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 23)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 27))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 159 29))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 159 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 159 34))))))) (Tropic.Lin.plus _ _ _ _ _ q160 _ q193) 0 (@Tropic.checked _ _ _ 159 rfl rfl)
        (Mist.Rule.bridge_s q7 q12 false q196 q201) :)
   exact Classical.byContradiction q203)

variable [Finite σ]

private lemma dup_control (ht : PeakBound w R t)
    (hi : X.Peak w t.base i) (hK : Enough X w K) (j : X.ι) :
    Control w R (transition t i j 1) (K^6) := by
  rw [transition_one]
  exact (gauss_homogeneous (X.dup_homogeneous j) (by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      let q3 := World.loss w 2
                                                      have q5 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
                                                      have q10 := fun (q8 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q8)
                                                      have q18 := fun (q1 : ¬0 ≤ q3) => have q12 := (fun (q6 : q3 = 2 ∧ ¬Mist.Ultra (World.v w)) => have q7 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3
                                                        (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left q6) :); have q11 := (Mist.Rule.bridge_nn q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q7)
                                                        (Classical.byContradiction q10) :); (q1 q11 :) :); have q13 := (And.left (Tropic.Op.orElim _ _ (World.loss_cases w 2) q12) :); have q14 := (@Iff.mp (q3 = 1)
                                                        (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) q5 q13 :); have q16 := (fun (q4 : Tropic.Good Mist.kit true false
                                                        (Tropic.Step.one Mist.kit)) => have q15 := (Mist.Rule.bridge_nn q3 (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero _ _ false q14) q4 :); (q1 q15 :) :);
                                                        (Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q16) :)
                                                      exact Classical.byContradiction q18))
    (X.dup_coeff_le w j) (ht.bound hi)).mono
      (by (set_option backward.isDefEq.respectTransparency false in
           let q2 := World.loss w (Nat.cast (Finset.card (MvPolynomial.support (AV.dup X j))))
           let q3 := (AV.slack X).toFun w
           have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
           let q5 := World.loss w 2
           let q7 : ℝ := Tropic.Op.mul Mist.kit q2 q3
           let q8 : ℝ := Tropic.Op.pow Mist.kit q5 4
           let q9 : ℝ := Tropic.Op.mul Mist.kit q7 q8
           let q10 : ℝ := Tropic.Op.pow Mist.kit K 6
           let q13 : ℝ := Tropic.Step.one Mist.kit
           let q17 := Real.log q7
           let q18 := Real.log q9
           let q19 : ℝ := Tropic.Op.sub Mist.kit q18 (Real.log q10)
           have q20 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2
                                                       (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q17)) (Tropic.fork Mist.kit 5
                                                       (Tropic.fork Mist.kit 4 (fun h => q17) fun h => Real.log q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit q17 (Real.log q8)))) (Tropic.fork Mist.kit 11
             (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q8)) q18) fun h => q18) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Real.log K))
             (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) fun h =>
             Tropic.Op.sub Mist.kit (Real.log q5) (Real.log K)))) }) 0 (Real.log q2) 55 rfl rfl
           have q21 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2
                                                       (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q17)) (Tropic.fork Mist.kit 5
                                                       (Tropic.fork Mist.kit 4 (fun h => q17) fun h => Real.log q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit q17 (Real.log q8)))) (Tropic.fork Mist.kit 11
             (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q8)) q18) fun h => q18) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Real.log K))
             (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) fun h =>
             Tropic.Op.sub Mist.kit (Real.log q5) (Real.log K)))) }) 1 (Real.log q3) 55 rfl rfl
           have q22 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2
                                                       (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q17)) (Tropic.fork Mist.kit 5
                                                       (Tropic.fork Mist.kit 4 (fun h => q17) fun h => Real.log q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit q17 (Real.log q8)))) (Tropic.fork Mist.kit 11
             (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q8)) q18) fun h => q18) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Real.log K))
             (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) fun h =>
             Tropic.Op.sub Mist.kit (Real.log q5) (Real.log K)))) }) 2 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) 55 rfl rfl
           have q23 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))
           have q24 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2
                                                       (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q17)) (Tropic.fork Mist.kit 5
                                                       (Tropic.fork Mist.kit 4 (fun h => q17) fun h => Real.log q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit q17 (Real.log q8)))) (Tropic.fork Mist.kit 11
             (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q8)) q18) fun h => q18) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Real.log K))
             (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) fun h =>
             Tropic.Op.sub Mist.kit (Real.log q5) (Real.log K)))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q17) 55 rfl rfl
           have q25 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2
                                                       (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q17)) (Tropic.fork Mist.kit 5
                                                       (Tropic.fork Mist.kit 4 (fun h => q17) fun h => Real.log q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit q17 (Real.log q8)))) (Tropic.fork Mist.kit 11
             (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q8)) q18) fun h => q18) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Real.log K))
             (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) fun h =>
             Tropic.Op.sub Mist.kit (Real.log q5) (Real.log K)))) }) 4 q17 55 rfl rfl
           have q26 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q17
           have q27 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ q22 q26)
           have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q22 q23) _ q27
           have q29 := Tropic.Lin.radd _ _ _ _ q25 _ _ (@Tropic.spot_intro _ _ 5 _ 55 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 55 rfl rfl) rfl
           have q30 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2
                                                       (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q17)) (Tropic.fork Mist.kit 5
                                                       (Tropic.fork Mist.kit 4 (fun h => q17) fun h => Real.log q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit q17 (Real.log q8)))) (Tropic.fork Mist.kit 11
             (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q8)) q18) fun h => q18) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Real.log K))
             (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) fun h =>
             Tropic.Op.sub Mist.kit (Real.log q5) (Real.log K)))) }) 8 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q8)) q18) 55 rfl rfl
           have q31 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2
                                                       (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q17)) (Tropic.fork Mist.kit 5
                                                       (Tropic.fork Mist.kit 4 (fun h => q17) fun h => Real.log q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit q17 (Real.log q8)))) (Tropic.fork Mist.kit 11
             (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q8)) q18) fun h => q18) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Real.log K))
             (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) fun h =>
             Tropic.Op.sub Mist.kit (Real.log q5) (Real.log K)))) }) 9 q18 55 rfl rfl
           have q32 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2
                                                       (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q17)) (Tropic.fork Mist.kit 5
                                                       (Tropic.fork Mist.kit 4 (fun h => q17) fun h => Real.log q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit q17 (Real.log q8)))) (Tropic.fork Mist.kit 11
             (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q8)) q18) fun h => q18) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Real.log K))
             (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) fun h =>
             Tropic.Op.sub Mist.kit (Real.log q5) (Real.log K)))) }) 7 (Tropic.Op.add Mist.kit q17 (Real.log q8)) 55 rfl rfl
           have q33 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q8)) q18
           have q34 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q32 q33)
           have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 55 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 55 rfl rfl) 1 4 (@Mist.Rule.log_pow q5 4))) _
             (Tropic.Lin.rzPlus _ _ _ q29 _ q34)
           have q36 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2
                                                       (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q17)) (Tropic.fork Mist.kit 5
                                                       (Tropic.fork Mist.kit 4 (fun h => q17) fun h => Real.log q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit q17 (Real.log q8)))) (Tropic.fork Mist.kit 11
             (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q8)) q18) fun h => q18) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Real.log K))
             (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) fun h =>
             Tropic.Op.sub Mist.kit (Real.log q5) (Real.log K)))) }) 10 (Real.log q10) 55 rfl rfl
           have q37 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2
                                                       (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q17)) (Tropic.fork Mist.kit 5
                                                       (Tropic.fork Mist.kit 4 (fun h => q17) fun h => Real.log q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit q17 (Real.log q8)))) (Tropic.fork Mist.kit 11
             (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q8)) q18) fun h => q18) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Real.log K))
             (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) fun h =>
             Tropic.Op.sub Mist.kit (Real.log q5) (Real.log K)))) }) 11 (Real.log K) 55 rfl rfl
           have q38 := Tropic.Lin.rscale _ _ _ _ q36 _ _ q37 _ _ (Mist.Rule.log_pow K 6)
           have q39 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 12 q19 55 rfl rfl) _ _ q36 _ _ q31 (Tropic.Op.subRow Mist.kit q18 (Real.log q10))
           have q40 := Tropic.Lin.rzPlus _ _ _ q38 _ (Tropic.Lin.rzNeg _ _ _ q39)
           have q41 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log K)
           have q42 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 14 _ 55 rfl rfl) _ _ q37 _ _ q21 q41
           have q43 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log K)
           have q44 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 15 _ 55 rfl rfl) _ _ q37 _ _ (@Tropic.spot_intro _ _ 6 _ 55 rfl rfl) q43
           have q45 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.rzTimes _ _ _ q44 4)
           have q46 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2
                                                       (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q17)) (Tropic.fork Mist.kit 5
                                                       (Tropic.fork Mist.kit 4 (fun h => q17) fun h => Real.log q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit q17 (Real.log q8)))) (Tropic.fork Mist.kit 11
             (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q8)) q18) fun h => q18) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Real.log K))
             (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) fun h =>
             Tropic.Op.sub Mist.kit (Real.log q5) (Real.log K)))) }) 13 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) 55 rfl rfl
           have q47 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log K)
           have q48 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q46 _ _ q37 _ _ q20 q47) _ q45
           have q49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q28 _ q35) _ (Tropic.Lin.rzPlus _ _ _ q40 _ q48)
           have q63 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q3)) (Tropic.Op.leSub Mist.kit q13 q3) (Slack.one_le (AV.slack X) w)
           have q65 := fun (q62 : ¬Tropic.Good Mist.kit true false q3) => have q64 := (Mist.Rule.bridge_nn q13 q3 true q63 (Tropic.Step.sign_cover _ _ q62) :); (Tropic.Step.pos_one _ q64 :)
           have q70 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 K)) (Tropic.Op.leSub Mist.kit q2 K) (Enough.dup hK j)
           have q74 := fun (q72 : Tropic.Good Mist.kit true true q3) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q13 q3 true q63 q72)
           have q75 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 K)) (Tropic.Op.leSub Mist.kit q3 K) (Enough.slack hK)
           have q76 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2
                                                       (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q17)) (Tropic.fork Mist.kit 5
                                                       (Tropic.fork Mist.kit 4 (fun h => q17) fun h => Real.log q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit q17 (Real.log q8)))) (Tropic.fork Mist.kit 11
             (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q8)) q18) fun h => q18) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Real.log K))
             (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) fun h =>
             Tropic.Op.sub Mist.kit (Real.log q5) (Real.log K)))) }) 14 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) 55 rfl rfl
           have q77 := Tropic.Lin.ofGood _ _ true q19 true _ _ q76 (Mist.Rule.bridge_lr q3 K false q75 q74)
           have q78 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 K)) (Tropic.Op.leSub Mist.kit q5 K) (Enough.loss hK)
           have q79 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3) (Tropic.fork Mist.kit 2
                                                       (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q17)) (Tropic.fork Mist.kit 5
                                                       (Tropic.fork Mist.kit 4 (fun h => q17) fun h => Real.log q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit q17 (Real.log q8)))) (Tropic.fork Mist.kit 11
             (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q8)) q18) fun h => q18) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Real.log K))
             (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) fun h =>
             Tropic.Op.sub Mist.kit (Real.log q5) (Real.log K)))) }) 15 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log K)) 55 rfl rfl
           have q89 := fun (q84 : Tropic.Good Mist.kit true true q10) => have q85 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit K q10 3 rfl) q84 :); have q86 := (@Iff.mp (Tropic.Good Mist.kit false false q10)
             (Tropic.Good Mist.kit false false K) (Tropic.Step.pow_zero_link Mist.kit K q10 5 rfl) q85 :); have q87 := (Mist.Rule.bridge_nn q3 K true q75 (Tropic.Step.of_zero Mist.kit K true q86) :);
             (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q13 q3 true q63 q87) :)
           have q98 := fun (q96 : ¬Tropic.Good Mist.kit true false q13) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q96)
           have q104 := fun (q1 : (¬q2 * q3 * q5 ^ 4 ≤ K ^ 6 :)) => have q12 := (fun (q6 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q10)) => have q11 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
             (Tropic.Op.sub Mist.kit q9 q10)) (Tropic.Op.leSub Mist.kit q9 q10) q6 :); (q1 q11 :) :); have q53 := (fun (q50 : Tropic.Good Mist.kit false false q7) => have q51 := (Tropic.Step.prod_left Mist.kit q7 q8 q9
             (@Eq.refl ℝ q9) q50 :); (Mist.Rule.bridge_pn q9 q10 false q12 (Tropic.Step.pow_even Mist.kit K q10 3 rfl) (Tropic.Step.of_zero Mist.kit q9 true q51) :) :); have q54 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
             (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q17) false (Mist.Rule.log_mul _ _ _ rfl q53) :); have q57 := (fun (q55 : Tropic.Good Mist.kit false false q9) => Mist.Rule.bridge_pn q9 q10 false q12
             (Tropic.Step.pow_even Mist.kit K q10 3 rfl) (Tropic.Step.of_zero Mist.kit q9 true q55) :); have q58 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q8)) q18) false
             (Mist.Rule.log_mul _ _ _ rfl q57) :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q24 q54) (Tropic.Pack.spot (Nat.pow 55 8))
             (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q30 q58) :); have q60 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q49) _ q59 :); have q69 := (fun (q61 : Tropic.Good Mist.kit true true q2) =>
             have q66 := (Tropic.Step.prod_sign _ _ _ q7 rfl _ _ q61 (Classical.byContradiction q65) :); have q67 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q66 (Tropic.Step.pow_even Mist.kit q5 q8 2 rfl) :);
             (Mist.Rule.bridge_pn q9 q10 false q12 (Tropic.Step.pow_even Mist.kit K q10 3 rfl) q67 :) :); have q71 := (Tropic.Lin.ofGood _ _ true q19 true _ _ q46 (Mist.Rule.bridge_lr q2 K false q70 q69) :); have q91 := (fun
             (q16 : ¬Tropic.Good Mist.kit true true q5) => have q80 := (Tropic.Lin.ofGood _ _ true q19 true _ _ q79 (Mist.Rule.bridge_lr q5 K false q78 q16) :); have q81 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 55 15))) q80 4 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))) q77 _ q81 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 55 13))) q71 _ q82 :); (Tropic.Lin.finish Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3)
                                                                              (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2)
                                                                              (Real.log q3)) q17)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q17) fun h => Real.log q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h =>
                                                                              Tropic.Op.add Mist.kit q17 (Real.log q8)))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
             (Tropic.Op.add Mist.kit q17 (Real.log q8)) q18) fun h => q18) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Real.log K)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q19) fun h =>
             Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log K)))) }) true q19 true
             (Tropic.Pack.spot (Nat.pow 55 12)) (@Tropic.spot_intro _ _ 12 _ 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
             (Nat.pow 55 0)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 4)))
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
             (Nat.pow 55 6)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 4)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 7)))) (Tropic.Pack.swap
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 8)) (Tropic.Pack.spot (Nat.pow 55 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 7)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 11)) 6))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12))
             (Tropic.Pack.spot (Nat.pow 55 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 13)) (Tropic.Pack.spot (Nat.pow 55 11)))
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 55 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 15)) (Tropic.Pack.spot (Nat.pow 55 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 6)))) 4))))) (Tropic.Pack.plus
             (Tropic.Pack.spot (Nat.pow 55 3)) (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14)))
             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15))) 4)))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q83) 0 (@Tropic.checked _ _ _ 55 rfl rfl) (Mist.Rule.bridge_s q9 q10 false q12 q89) :) :); have q93 := (fun
             (q14 : q5 = 2 ∧ ¬Mist.Ultra (World.v w)) => have q15 := (@Iff.mp (q5 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q5 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q5 (Mist.Rule.nat 2)) (And.left q14) :);
             (Mist.Rule.bridge_np q5 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q15) (Mist.Rule.pos_nat 0) (Classical.byContradiction q91) :) :); have q94 := (And.left (Tropic.Op.orElim _ _ (World.loss_cases w 2) q93) :);
             have q95 := (@Iff.mp (q5 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q5 q13)) (Tropic.Op.eqSub Mist.kit q5 q13) q94 :); have q99 := (Mist.Rule.bridge_nn q5 q13 false (Tropic.Step.of_zero _ _ false q95)
             (Classical.byContradiction q98) :); have q100 := (Tropic.Step.sign_zero Mist.kit q5 q99 (Classical.byContradiction q91) :); have q101 := (@Iff.mpr (Tropic.Good Mist.kit false false q8) (Tropic.Good Mist.kit false false q5)
             (Tropic.Step.pow_zero_link Mist.kit q5 q8 3 rfl) q100 :); have q102 := (Tropic.Step.prod_right Mist.kit q7 q8 q9 (@Eq.refl ℝ q9) q101 :);
             (Mist.Rule.bridge_pn q9 q10 false q12 (Tropic.Step.pow_even Mist.kit K q10 3 rfl) (Tropic.Step.of_zero Mist.kit q9 true q102) :)
           exact Classical.byContradiction q104))

private lemma step (ht : PeakBound w R t) (hi : X.Peak w t.base i)
    (hj : X.Peak w ((2 : ℕ) • t).base j) (hK : Enough X w K) :
    Control w (R * K^28) (transition t i j 1)⁻¹ (K^6) :=
  ((ht.dup_control hi hK j).reciprocal ht.pos (one_le_pow₀ hK.one)
    (one_le_pow₀ hK.one) (dup_lower hi hj hK)
    (by (set_option backward.isDefEq.respectTransparency false in
         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let q3 := World.loss w 2
         let q5 : ℝ := Tropic.Op.pow Mist.kit q3 2
         let q6 : ℝ := Tropic.Op.mul Mist.kit q5 (Tropic.Op.pow Mist.kit K 6)
         let q7 : ℝ := Tropic.Op.mul Mist.kit q6 (Tropic.Op.pow Mist.kit K 5)
         let q8 : ℝ := Tropic.Op.mul Mist.kit R q7
         let q9 : ℝ := Tropic.Op.pow Mist.kit K 28
         let q10 : ℝ := Tropic.Op.mul Mist.kit R q9
         have q14 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) R
         have q16 := fun (q13 : ¬Tropic.Good Mist.kit true false R) => @Iff.mp (0 < R) (¬Tropic.Good Mist.kit true true R) q14 (pos ht) (Tropic.Step.sign_cover _ _ q13)
         have q17 := Tropic.Step.prod_sign Mist.kit R q9 q10 (@Eq.refl ℝ q10) false false (Classical.byContradiction q16) (Tropic.Step.pow_even Mist.kit K q9 14 rfl)
         have q18 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
         let q22 := Real.log q6
         let q23 := Real.log q7
         let q24 := Real.log q8
         let q25 : ℝ := Tropic.Op.sub Mist.kit q24 (Real.log q10)
         let q26 : (Tropic.Basis Mist.kit) := { base := 28833478899, env := Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) (Tropic.fork Mist.kit 1 (fun h =>
                                                  Real.log q3) fun h => Real.log (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log
                                                  (Tropic.Op.pow Mist.kit K 6))) (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q22) fun h => q22)))
                                                  (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5)) fun h => Tropic.Op.add Mist.kit q22 (Real.log
                                                  (Tropic.Op.pow Mist.kit K 5))) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q22 (Real.log (Tropic.Op.pow Mist.kit K 5))) q23) fun h => q23))
                                                  (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log R) fun h => Tropic.Op.add Mist.kit (Real.log R) q23) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log R) q23) q24) fun h => q24)))) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Real.log q9)
           fun h => Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) (Real.log q10)) fun h => Real.log q10))
           (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 19 (fun h => q25) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log
           (Tropic.Step.one Mist.kit))) fun h => Real.log (Tropic.Step.one Mist.kit)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 23 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h =>
           Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 25 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) fun h => Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h =>
           Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))) fun h => Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 29 (fun h =>
           Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 2)))))) }
         have q27 := Tropic.spot_intro Mist.kit q26 0 (Real.log q5) 28833478899 rfl rfl
         have q28 := Tropic.spot_intro Mist.kit q26 1 (Real.log q3) 28833478899 rfl rfl
         have q29 := Tropic.Lin.rscale _ _ _ _ q27 _ _ q28 _ _ (Mist.Rule.log_pow q3 2)
         have q30 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) 20000
         have q31 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.rscale _ q26 _ _ (@Tropic.spot_intro _ q26 2 _ 28833478899 rfl rfl) _ _ (@Tropic.spot_intro _ q26 3 _ 28833478899 rfl rfl) 1 6
           (@Mist.Rule.log_pow K 6))) 20000
         have q32 := Tropic.spot_intro Mist.kit q26 6 q22 28833478899 rfl rfl
         have q33 := Tropic.spot_intro Mist.kit q26 5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q22) 28833478899 rfl rfl
         have q34 := Tropic.spot_intro Mist.kit q26 4 (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) 28833478899 rfl rfl
         have q35 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q22
         have q36 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q33 _ _ q32 _ _ q34 q35)
         have q37 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.rscale _ q26 _ _ (@Tropic.spot_intro _ q26 7 _ 28833478899 rfl rfl) _ _ (@Tropic.spot_intro _ q26 3 _ 28833478899 rfl rfl) 1 5
           (@Mist.Rule.log_pow K 5))) 20000
         have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q36 20000) _ q37
         have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q26 _ (@Tropic.Lin.radd _ q26 _ _ q27 _ _ (@Tropic.spot_intro _ q26 2 _ 28833478899 rfl rfl) _ _ (@Tropic.spot_intro _ q26 4 _ 28833478899 rfl rfl) rfl) 20000) _ q38
         have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q31) _ q39
         have q41 := Tropic.spot_intro Mist.kit q26 10 q23 28833478899 rfl rfl
         have q42 := Tropic.spot_intro Mist.kit q26 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q22 (Real.log (Tropic.Op.pow Mist.kit K 5))) q23) 28833478899 rfl rfl
         have q43 := Tropic.spot_intro Mist.kit q26 8 (Tropic.Op.add Mist.kit q22 (Real.log (Tropic.Op.pow Mist.kit K 5))) 28833478899 rfl rfl
         have q44 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q22 (Real.log (Tropic.Op.pow Mist.kit K 5))) q23
         have q45 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q42 _ _ q41 _ _ q43 q44)
         have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q26 _ (@Tropic.Lin.radd _ q26 q22 _ q32 _ _ (@Tropic.spot_intro _ q26 7 _ 28833478899 rfl rfl) _ _ (@Tropic.spot_intro _ q26 8 _ 28833478899 rfl rfl) rfl) 20000) _
           (Tropic.Lin.rzTimes _ _ _ q45 20000)
         have q47 := Tropic.spot_intro Mist.kit q26 14 q24 28833478899 rfl rfl
         have q48 := Tropic.spot_intro Mist.kit q26 13 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) q23) q24) 28833478899 rfl rfl
         have q49 := Tropic.spot_intro Mist.kit q26 12 (Tropic.Op.add Mist.kit (Real.log R) q23) 28833478899 rfl rfl
         have q50 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log R) q23) q24
         have q51 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q48 _ _ q47 _ _ q49 q50)
         have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q51 20000) _ (@Tropic.Lin.rzTimes _ q26 _ (@Tropic.Lin.rscale _ q26 _ _ (@Tropic.spot_intro _ q26 15 _ 28833478899 rfl rfl) _ _
           (@Tropic.spot_intro _ q26 3 _ 28833478899 rfl rfl) 1 28 (@Mist.Rule.log_pow K 28)) 20000)
         have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 11 _ 28833478899 rfl rfl) q23 _ q41 _ _ (@Tropic.spot_intro _ q26 12 _ 28833478899 rfl rfl) rfl) 20000) _ q52
         have q54 := Tropic.Lin.rzPlus _ _ _ q40 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q53)
         have q55 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 11 _ 28833478899 rfl rfl) _ _ (@Tropic.spot_intro _ q26 15 _ 28833478899 rfl rfl) _ _
           (@Tropic.spot_intro _ q26 16 _ 28833478899 rfl rfl) rfl)) 20000
         have q56 := Tropic.Lin.rzPlus _ _ _ q55 _ (@Tropic.Lin.rzTimes _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 17 _ 28833478899 rfl rfl) _ _ (@Tropic.spot_intro _ q26 18 _ 28833478899 rfl rfl) _ _
           (@Tropic.spot_intro _ q26 16 _ 28833478899 rfl rfl) (@Tropic.Op.subRow _ _ _)) 20000)
         have q57 := Tropic.spot_intro Mist.kit q26 19 q25 28833478899 rfl rfl
         have q58 := Tropic.spot_intro Mist.kit q26 18 (Real.log q10) 28833478899 rfl rfl
         have q59 := Tropic.Lin.radd _ _ _ _ q57 _ _ q58 _ _ q47 (Tropic.Op.subRow Mist.kit q24 (Real.log q10))
         have q60 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q59) 20000
         have q61 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.rscale _ q26 _ _ (@Tropic.spot_intro _ q26 23 _ 28833478899 rfl rfl) _ _ (@Tropic.spot_intro _ q26 24 _ 28833478899 rfl rfl) 1 100000
           (@Mist.Rule.scale_row _ 100000))) 3
         have q62 := Tropic.spot_intro Mist.kit q26 3 (Real.log K) 28833478899 rfl rfl
         have q63 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log K)
         have q64 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q26 20 _ 28833478899 rfl rfl) _ _ q62 _ _ q28 q63
         have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q64 340000) _ q61
         have q66 := Tropic.Lin.rzPlus _ _ _ q56 _ (Tropic.Lin.rzPlus _ _ _ q60 _ q65)
         have q67 := Tropic.spot_intro Mist.kit q26 25 (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) 28833478899 rfl rfl
         have q68 := Tropic.spot_intro Mist.kit q26 23 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 28833478899 rfl rfl
         have q69 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
         have q70 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q26 27 _ 28833478899 rfl rfl) _ _ q67 _ _ q68 q69
         have q71 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q70) 207945
         have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q26 _ (@Tropic.Lin.rscale _ q26 _ _ (@Tropic.spot_intro _ q26 25 _ 28833478899 rfl rfl) _ _ (@Tropic.spot_intro _ q26 26 _ 28833478899 rfl rfl) 1 69314
           (@Mist.Rule.scale_row _ 69314)) 207945) _ q71
         have q73 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.rscale _ q26 _ _ (@Tropic.spot_intro _ q26 28 _ 28833478899 rfl rfl) _ _ (@Tropic.spot_intro _ q26 26 _ 28833478899 rfl rfl) 1 69315
           (@Mist.Rule.scale_row _ 69315))) 207942
         have q74 := Tropic.spot_intro Mist.kit q26 24 (Real.log (Mist.Rule.nat 2)) 28833478899 rfl rfl
         have q75 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 2))
         have q76 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q26 30 _ 28833478899 rfl rfl) _ _ q74 _ _ q28 q75
         have q77 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q76) 300000
         have q78 := Tropic.spot_intro Mist.kit q26 28 (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) 28833478899 rfl rfl
         have q79 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))
         have q80 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q26 29 _ 28833478899 rfl rfl) _ _ q78 _ _ q68 q79
         have q81 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q80 207942) _ q77
         have q82 := Tropic.Lin.rzPlus _ _ _ q72 _ (Tropic.Lin.rzPlus _ _ _ q73 _ q81)
         have q83 := Tropic.Lin.rzPlus _ _ _ q54 _ (Tropic.Lin.rzPlus _ _ _ q66 _ q82)
         have q98 := fun (q96 : Tropic.Good Mist.kit false false R) => @Iff.mp (0 < R) (¬Tropic.Good Mist.kit true true R) q14 (pos ht) (Tropic.Step.of_zero Mist.kit R true q96)
         have q104 := Tropic.Step.pow_zero_link Mist.kit K (Tropic.Op.pow Mist.kit K 6) 5 rfl
         have q115 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 K)) (Tropic.Op.leSub Mist.kit q3 K) (Enough.loss hK)
         have q120 := fun (q118 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)))) => Mist.Rule.log_two_lower
           (@Tropic.Step.sign_cover _ _ q118)
         have q121 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro _ q26 27 _ 28833478899 rfl rfl) (Classical.byContradiction q120)
         have q122 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 28833478899 27)) q121 207945
         have q123 := Tropic.Lin.ofGood _ _ true q25 true _ _ (@Tropic.spot_intro _ q26 29 _ 28833478899 rfl rfl) (@Tropic.Step.sign_cover _ _ Mist.Rule.log_two_upper)
         have q124 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 29))) q123 207942
         have q126 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.rscale _ q26 _ _ (@Tropic.spot_intro _ q26 2 _ 28833478899 rfl rfl) _ _ q62 1 6 (@Mist.Rule.log_pow K 6))) _ (@Tropic.Lin.radd _ q26 _ _ q27 _ _
           (@Tropic.spot_intro _ q26 2 _ 28833478899 rfl rfl) _ _ q34 rfl)
         have q127 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) _ q126
         have q128 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.rscale _ q26 _ _ (@Tropic.spot_intro _ q26 7 _ 28833478899 rfl rfl) _ _ q62 1 5 (@Mist.Rule.log_pow K 5)))
         have q129 := Tropic.Lin.rzPlus _ _ _ q128 _ (@Tropic.Lin.rzPlus _ q26 _ (@Tropic.Lin.radd _ q26 q22 _ q32 _ _ (@Tropic.spot_intro _ q26 7 _ 28833478899 rfl rfl) _ _ q43 rfl) _ q45)
         have q130 := Tropic.spot_intro Mist.kit q26 15 (Real.log q9) 28833478899 rfl rfl
         have q131 := Tropic.Lin.rscale _ _ _ _ q130 _ _ q62 _ _ (Mist.Rule.log_pow K 28)
         have q132 := Tropic.Lin.rzPlus _ _ _ q131 _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 11 _ 28833478899 rfl rfl) _ _ q130 _ _ (@Tropic.spot_intro _ q26 16 _ 28833478899 rfl rfl) rfl))
         have q133 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 11 _ 28833478899 rfl rfl) q23 _ q41 _ _ q49 rfl) _ q51) _ q132
         have q134 := Tropic.spot_intro Mist.kit q26 22 (Real.log (Tropic.Step.one Mist.kit)) 28833478899 rfl rfl
         have q135 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log (Tropic.Step.one Mist.kit))
         have q136 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q26 21 _ 28833478899 rfl rfl) _ _ q134 _ _ q28 q135
         have q137 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q136) 15
         have q138 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q26 _ q64 17) _ q137
         have q139 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 17 _ 28833478899 rfl rfl) _ _ q58 _ _ (@Tropic.spot_intro _ q26 16 _ 28833478899 rfl rfl)
           (@Tropic.Op.subRow _ _ _)) _ (Tropic.Lin.rzNeg _ _ _ q59)) _ q138
         have q140 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q127 _ q129) _ (Tropic.Lin.rzPlus _ _ _ q133 _ q139)
         have q145 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
         have q146 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 28833478899 22)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q134 q145) 15
         have q172 := fun (q170 : ¬Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q170)
         have q179 := fun (q1 : (¬R * (q3 ^ 2 * K ^ 6 * K ^ 5) ≤ R * K ^ 28 :)) => have q12 := (fun (q4 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q10)) => have q11 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
           (Tropic.Op.sub Mist.kit q8 q10)) (Tropic.Op.leSub Mist.kit q8 q10) q4 :); (q1 q11 :) :); have q87 := (fun (q84 : Tropic.Good Mist.kit false false q6) => have q85 := (Tropic.Step.prod_left Mist.kit q6
           (Tropic.Op.pow Mist.kit K 5) q7 (@Eq.refl ℝ q7) q84 :); have q86 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ (Classical.byContradiction q16) (Tropic.Step.of_zero Mist.kit q7 true q85) :);
           (Mist.Rule.bridge_pn q8 q10 false q12 q17 q86 :) :); have q88 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.pow Mist.kit K 6))) q22) false
           (Mist.Rule.log_mul _ _ _ rfl q87) :); have q89 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 28833478899 5)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q33 q88) 20000 :); have q90 := (Tropic.Lin.plus _ _ _ _ _
           (Tropic.Lin.ofZero _ _ true q25 _ q83) _ q89 :); have q93 := (fun (q91 : Tropic.Good Mist.kit false false q7) => have q92 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ (Classical.byContradiction q16)
           (Tropic.Step.of_zero Mist.kit q7 true q91) :); (Mist.Rule.bridge_pn q8 q10 false q12 q17 q92 :) :); have q94 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q22 (Real.log
           (Tropic.Op.pow Mist.kit K 5))) q23) false (Mist.Rule.log_mul _ _ _ rfl q93) :); have q95 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 28833478899 9)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q42 q94) 20000 :);
           have q99 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit R q7 q8 rfl q98 q93) :); have q100 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) q23) q24) false q99 :);
           have q101 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 28833478899 13)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q48 q100) 20000 :); have q102 := (Tropic.Lin.plus _ _ _ _ _ q90 _ (Tropic.Lin.plus _ _ _ _ _ q95 _ q101) :);
           have q110 := (fun (q103 : Tropic.Good Mist.kit false false q9) => have q105 := (@Iff.mp (Tropic.Good Mist.kit false false q9) (Tropic.Good Mist.kit false false K) (Tropic.Step.pow_zero_link Mist.kit K q9 27 rfl) q103 :);
           have q106 := (@Iff.mpr (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit K 6)) (Tropic.Good Mist.kit false false K) q104 q105 :); have q107 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl ℝ q6) q106 :);
           have q108 := (Tropic.Step.prod_left Mist.kit q6 (Tropic.Op.pow Mist.kit K 5) q7 (@Eq.refl ℝ q7) q107 :); have q109 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ (Classical.byContradiction q16)
           (Tropic.Step.of_zero Mist.kit q7 true q108) :); (Mist.Rule.bridge_pn q8 q10 false q12 q17 q109 :) :); have q111 := (Tropic.Step.prod_nz Mist.kit R q9 q10 rfl q98 q110 :); have q112 := (Tropic.Step.of_zero Mist.kit
           (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) (Real.log q9)) (Real.log q10)) true (Mist.Rule.log_mul _ _ _ rfl q111) :); have q113 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _
           (@Tropic.spot_intro _ q26 17 _ 28833478899 rfl rfl) q112 :); have q114 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 17))) q113 20000 :); have q141 := (Tropic.Lin.plus _ _ _ _ _
           (Tropic.Lin.ofZero _ _ true q25 _ q140) (Tropic.Pack.spot (Nat.pow 28833478899 5)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q33 q88) :); have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 28833478899 9))
           (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q42 q94) (Tropic.Pack.spot (Nat.pow 28833478899 13)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q48 q100) :); have q155 := (fun (q153 : Tropic.Good Mist.kit true true q10) =>
           Tropic.Step.prod_nz Mist.kit R q9 q10 rfl q98 q110 (Tropic.Step.sign_zero _ _ q17 q153) :); have q165 := (fun (q21 : ¬Tropic.Good Mist.kit true true q3) => have q116 := (Tropic.Lin.ofGood _ _ true q25 true _ _
           (@Tropic.spot_intro _ q26 20 _ 28833478899 rfl rfl) (Mist.Rule.bridge_lr q3 K false q115 q21) :); have q117 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 20))) q116 340000 :);
           have q143 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 20))) q116 17 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 28833478899 17))) q113 _ q143 :); have q157 := (fun (q125 : ¬(q3 = 2 ∧ ¬Mist.Ultra (World.v w))) => have q147 := (Tropic.Step.of_zero _ _ false (@Iff.mp _ _ q18 (@And.left _ _ (@Tropic.Op.orElim _ _
           (World.loss_cases w 2) q125))) :); have q148 := (Mist.Rule.bridge_l q3 (Tropic.Step.one Mist.kit) false q147 (Tropic.Step.pos_one Mist.kit) :); have q149 := (Tropic.Lin.ofGood _ _ true q25 false _ _
           (@Tropic.spot_intro _ q26 21 _ 28833478899 rfl rfl) q148 :); have q150 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 28833478899 21)) q149 15 :); have q151 := (Tropic.Lin.plus _ _ _ _ _ q144 _
           (Tropic.Lin.plus _ _ _ _ _ q146 _ q150) :); have q152 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q141 _ q142) _ q151 :); (Tropic.Lin.finish Mist.kit q26 true q25 true (Tropic.Pack.spot (Nat.pow 28833478899 19)) q57
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 0)) 1) (Tropic.Pack.swap
           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
           (Tropic.Pack.spot (Nat.pow 28833478899 3)) 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 0)) (Tropic.Pack.spot (Nat.pow 28833478899 2))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 28833478899 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 5)) (Tropic.Pack.spot (Nat.pow 28833478899 6))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 28833478899 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
           (Nat.pow 28833478899 3)) 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 6)) (Tropic.Pack.spot (Nat.pow 28833478899 7))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 28833478899 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 9)) (Tropic.Pack.spot (Nat.pow 28833478899 10))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 28833478899 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 11)) (Tropic.Pack.spot (Nat.pow 28833478899 10))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 28833478899 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 13)) (Tropic.Pack.spot (Nat.pow 28833478899 14))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 28833478899 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 3)) 28)))
           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 11)) (Tropic.Pack.spot (Nat.pow 28833478899 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 16))))))) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 17)) (Tropic.Pack.spot (Nat.pow 28833478899 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 16)))) (Tropic.Pack.swap
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 19)) (Tropic.Pack.spot (Nat.pow 28833478899 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 14)))))) (Tropic.Pack.plus (Tropic.Pack.times
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 20)) (Tropic.Pack.spot (Nat.pow 28833478899 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 1)))) 17) (Tropic.Pack.times (Tropic.Pack.swap
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 21)) (Tropic.Pack.spot (Nat.pow 28833478899 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 1))))) 15))))) (Tropic.Pack.spot
           (Nat.pow 28833478899 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 9)) (Tropic.Pack.spot (Nat.pow 28833478899 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 28833478899 17))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 20))) 17)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 22)) 15) (Tropic.Pack.times
           (Tropic.Pack.spot (Nat.pow 28833478899 21)) 15)))) q152 0 (@Tropic.checked _ q26 _ 28833478899 rfl rfl) (Mist.Rule.bridge_s q8 q10 false q12 q155) :) :); have q158 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false
           (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left (Classical.byContradiction q157)) :); have q159 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q3)
           (Real.log (Mist.Rule.nat 2))) false (Mist.Rule.bridge_eq _ _ q158) :); have q160 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro _ q26 30 _ 28833478899 rfl rfl) q159 :); have q161 := (Tropic.Lin.times _ _ _ _
           (Tropic.Pack.spot (Nat.pow 28833478899 30)) q160 300000 :); have q162 := (Tropic.Lin.plus _ _ _ _ _ q122 _ (Tropic.Lin.plus _ _ _ _ _ q124 _ q161) :); have q163 := (Tropic.Lin.plus _ _ _ _ _
           (Tropic.Lin.plus _ _ _ _ _ q114 _ q117) _ q162 :); (Tropic.Lin.finish Mist.kit q26 true q25 true (Tropic.Pack.spot (Nat.pow 28833478899 19)) (@Tropic.spot_intro _ _ 19 _ 28833478899 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 0)) 1) (Tropic.Pack.swap
           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 1)) 2)))) 20000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 2)) 1) (Tropic.Pack.swap
           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 3)) 6)))) 20000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 0)) (Tropic.Pack.spot
           (Nat.pow 28833478899 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 4)))) 20000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 5))
           (Tropic.Pack.spot (Nat.pow 28833478899 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 4))))) 20000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
           (Nat.pow 28833478899 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 3)) 5)))) 20000)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 28833478899 6)) (Tropic.Pack.spot (Nat.pow 28833478899 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 8)))) 20000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 28833478899 9)) (Tropic.Pack.spot (Nat.pow 28833478899 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 8))))) 20000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 11)) (Tropic.Pack.spot (Nat.pow 28833478899 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 12)))) 20000) (Tropic.Pack.plus (Tropic.Pack.times
           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 13)) (Tropic.Pack.spot (Nat.pow 28833478899 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 12))))) 20000)
           (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 3)) 28))) 20000))))) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 11)) (Tropic.Pack.spot (Nat.pow 28833478899 15))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 28833478899 16))))) 20000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 17)) (Tropic.Pack.spot (Nat.pow 28833478899 18))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 28833478899 16)))) 20000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 19)) (Tropic.Pack.spot
           (Nat.pow 28833478899 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 14))))) 20000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 20))
           (Tropic.Pack.spot (Nat.pow 28833478899 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 1)))) 340000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
           (Nat.pow 28833478899 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 24)) 100000)))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
           (Tropic.Pack.spot (Nat.pow 28833478899 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 26)) 69314))) 207945) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 28833478899 27)) (Tropic.Pack.spot (Nat.pow 28833478899 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 23))))) 207945)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 26)) 69315)))) 207942) (Tropic.Pack.plus (Tropic.Pack.times
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 29)) (Tropic.Pack.spot (Nat.pow 28833478899 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 23)))) 207942) (Tropic.Pack.times
           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 28833478899 30)) (Tropic.Pack.spot (Nat.pow 28833478899 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 1))))) 300000))))))
           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 5)) 20000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 9)) 20000) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 13)) 20000)))
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 17))) 20000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 20))) 340000))
           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 28833478899 27)) 207945) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 28833478899 29))) 207942) (Tropic.Pack.times
           (Tropic.Pack.spot (Nat.pow 28833478899 30)) 300000))))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q163) 19999 (@Tropic.checked _ q26 _ 28833478899 rfl rfl) (Mist.Rule.bridge_s q8 q10 false q12 q155) :) :); have q167 := (fun
           (q19 : q3 = 2 ∧ ¬Mist.Ultra (World.v w)) => have q20 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left q19) :);
           (Mist.Rule.bridge_np q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q20) (Mist.Rule.pos_nat 0) (Classical.byContradiction q165) :) :); have q168 := (And.left (Tropic.Op.orElim _ _ (World.loss_cases w 2) q167) :);
           have q169 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) q18 q168 :); have q173 := (Mist.Rule.bridge_nn q3 (Tropic.Step.one Mist.kit) false
           (Tropic.Step.of_zero _ _ false q169) (Classical.byContradiction q172) :); have q174 := (Tropic.Step.sign_zero Mist.kit q3 q173 (Classical.byContradiction q165) :); have q175 := (@Iff.mpr (Tropic.Good Mist.kit false false q5)
           (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q5 1 rfl) q174 :); have q176 := (Tropic.Step.prod_left Mist.kit q5 (Tropic.Op.pow Mist.kit K 6) q6 (@Eq.refl ℝ q6) q175 :);
           have q177 := (Tropic.Step.prod_left Mist.kit q6 (Tropic.Op.pow Mist.kit K 5) q7 (@Eq.refl ℝ q7) q176 :); have q178 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ (Classical.byContradiction q16)
           (Tropic.Step.of_zero Mist.kit q7 true q177) :); (Mist.Rule.bridge_pn q8 q10 false q12 q17 q178 :)
         exact Classical.byContradiction q179))).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           let q3 := World.loss w 2
                                                           let q6 : ℝ := Tropic.Op.mul Mist.kit q3 (Tropic.Op.pow Mist.kit K 5)
                                                           let q7 : ℝ := Tropic.Op.pow Mist.kit K 6
                                                           let q11 := Real.log q6
                                                           let q12 : ℝ := Tropic.Op.sub Mist.kit q11 (Real.log q7)
                                                           have q13 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                                                                                       fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                                                       (Tropic.Op.pow Mist.kit K 5)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                             (Real.log q3) (Real.log (Tropic.Op.pow Mist.kit K 5))) q11) fun h => q11) (Tropic.fork Mist.kit 6 (fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => q12) fun h =>
                                                             Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) 2 (Real.log q3) 29 rfl rfl
                                                           have q14 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                                                                                       fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                                                       (Tropic.Op.pow Mist.kit K 5)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                             (Real.log q3) (Real.log (Tropic.Op.pow Mist.kit K 5))) q11) fun h => q11) (Tropic.fork Mist.kit 6 (fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => q12) fun h =>
                                                             Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) 0 (Real.log (Tropic.Op.pow Mist.kit K 5)) 29 rfl rfl
                                                           have q15 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                                                                                       fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                                                       (Tropic.Op.pow Mist.kit K 5)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                             (Real.log q3) (Real.log (Tropic.Op.pow Mist.kit K 5))) q11) fun h => q11) (Tropic.fork Mist.kit 6 (fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => q12) fun h =>
                                                             Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) 3 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log (Tropic.Op.pow Mist.kit K 5))) 29 rfl rfl
                                                           have q16 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q3) (Real.log (Tropic.Op.pow Mist.kit K 5)))
                                                           have q17 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                                                                                       fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                                                       (Tropic.Op.pow Mist.kit K 5)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                             (Real.log q3) (Real.log (Tropic.Op.pow Mist.kit K 5))) q11) fun h => q11) (Tropic.fork Mist.kit 6 (fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => q12) fun h =>
                                                             Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) 4 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log (Tropic.Op.pow Mist.kit K 5))) q11) 29 rfl rfl
                                                           have q18 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                                                                                       fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                                                       (Tropic.Op.pow Mist.kit K 5)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                             (Real.log q3) (Real.log (Tropic.Op.pow Mist.kit K 5))) q11) fun h => q11) (Tropic.fork Mist.kit 6 (fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => q12) fun h =>
                                                             Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) 5 q11 29 rfl rfl
                                                           have q19 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log (Tropic.Op.pow Mist.kit K 5))) q11
                                                           have q20 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q15 q19)
                                                           have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q16) _ q20
                                                           have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 29 rfl rfl) 1 5
                                                             (@Mist.Rule.log_pow K 5))) _ q21
                                                           have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 7 q12 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 29 rfl rfl) _ _ q18 (Tropic.Op.subRow Mist.kit q11 (Real.log q7))
                                                           have q24 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log K)
                                                           have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 8 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 29 rfl rfl) _ _ q13 q24
                                                           have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ q25
                                                           have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 29 rfl rfl) 1 6
                                                             (@Mist.Rule.log_pow K 6)) _ q26
                                                           have q28 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q27)
                                                           have q33 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 K)) (Tropic.Op.leSub Mist.kit q3 K) (Enough.loss hK)
                                                           have q34 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5))
                                                                                                       fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                                                       (Tropic.Op.pow Mist.kit K 5)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                             (Real.log q3) (Real.log (Tropic.Op.pow Mist.kit K 5))) q11) fun h => q11) (Tropic.fork Mist.kit 6 (fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => q12) fun h =>
                                                             Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) 8 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) 29 rfl rfl
                                                           have q38 := Tropic.Step.pow_zero_link Mist.kit K (Tropic.Op.pow Mist.kit K 5) 4 rfl
                                                           have q50 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
                                                           have q55 := fun (q53 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q53)
                                                           have q62 := fun (q60 : ¬Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q60)
                                                           have q64 := fun (q1 : (¬q3 * K ^ 5 ≤ K ^ 6 :)) => have q9 := (fun (q5 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q7)) => have q8 := (@Iff.mpr _
                                                             (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q7)) (Tropic.Op.leSub Mist.kit q6 q7) q5 :); (q1 q8 :) :); have q31 := (fun
                                                             (q29 : Tropic.Good Mist.kit false false q6) => Mist.Rule.bridge_pn q6 q7 false q9 (Tropic.Step.pow_even Mist.kit K q7 3 rfl) (Tropic.Step.of_zero Mist.kit q6 true q29) :);
                                                             have q32 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log (Tropic.Op.pow Mist.kit K 5))) q11) false
                                                             (Mist.Rule.log_mul _ _ _ rfl q31) :); have q44 := (fun (q37 : Tropic.Good Mist.kit true true q7) => have q39 := (Tropic.Step.sign_zero _ _
                                                             (Tropic.Step.pow_even Mist.kit K q7 3 rfl) q37 :); have q40 := (@Iff.mp (Tropic.Good Mist.kit false false q7) (Tropic.Good Mist.kit false false K)
                                                             (Tropic.Step.pow_zero_link Mist.kit K q7 5 rfl) q39 :); have q41 := (@Iff.mpr (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit K 5))
                                                             (Tropic.Good Mist.kit false false K) q38 q40 :); have q42 := (Tropic.Step.prod_right _ q3 _ q6 (@Eq.refl ℝ q6) q41 :); (Mist.Rule.bridge_pn q6 q7 false q9
                                                             (Tropic.Step.pow_even Mist.kit K q7 3 rfl) (Tropic.Step.of_zero Mist.kit q6 true q42) :) :); have q46 := (fun (q10 : ¬Tropic.Good Mist.kit true true q3) =>
                                                             have q35 := (Tropic.Lin.ofGood _ _ true q12 true _ _ q34 (Mist.Rule.bridge_lr q3 K false q33 q10) :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 4))
                                                             (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q17 q32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q35 :); (Tropic.Lin.finish Mist.kit
                                                             ({ base := 29, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 5)) fun h => Real.log K)
                                                                  (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log (Tropic.Op.pow Mist.kit K 5)))) (Tropic.fork Mist.kit 5
                                                             (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log (Tropic.Op.pow Mist.kit K 5))) q11) fun h => q11) (Tropic.fork Mist.kit 6
                                                             (fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) true q12 true (Tropic.Pack.spot (Nat.pow 29 7))
                                                             (@Tropic.spot_intro _ _ 7 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                             (Nat.pow 29 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                             (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                             (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                             (Tropic.Pack.spot (Nat.pow 29 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q36) 0 (@Tropic.checked _ _ _ 29 rfl rfl) (Mist.Rule.bridge_s q6 q7 false q9 q44) :) :);
                                                             have q49 := (fun (q4 : Tropic.Good Mist.kit true false K) => have q47 := (Tropic.Step.prod_sign _ _ _ q6 rfl _ _ (Classical.byContradiction q46) (@Iff.mpr _ _
                                                             (@Tropic.Step.pow_odd _ K _ 2 rfl _) q4) :); (Mist.Rule.bridge_pn q6 q7 false q9 (Tropic.Step.pow_even Mist.kit K q7 3 rfl) q47 :) :); have q57 := (fun (q51 : q3 = 2 ∧ ¬Mist.Ultra
                                                             (World.v w)) => have q52 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2))
                                                             (And.left q51) :); have q56 := (Mist.Rule.bridge_nn q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q52) (Classical.byContradiction q55) :);
                                                             (Mist.Rule.bridge_np q3 K true q33 q49 q56 :) :); have q58 := (And.left (Tropic.Op.orElim _ _ (World.loss_cases w 2) q57) :); have q59 := (@Iff.mp (q3 = 1)
                                                             (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) q50 q58 :); have q63 := (Mist.Rule.bridge_nn q3 (Tropic.Step.one Mist.kit) false
                                                             (Tropic.Step.of_zero _ _ false q59) (Classical.byContradiction q62) :); (Mist.Rule.bridge_np q3 K true q33 q49 q63 :)
                                                           exact Classical.byContradiction q64))

lemma iterate (ht : PeakBound w R t) (hi : X.Peak w t.base i)
    (hK : Enough X w K) (l : ℕ) :
    PeakBound w (R * (K^28)^l) ((2 ^ l : ℕ) • t) ∧
      ∃ j, X.Peak w ((2 ^ l : ℕ) • t).base j ∧
        Control w (R * (K^28)^l) (transition t i j l)⁻¹ ((K^6)^(4^l-1)) := by
  induction l with
  | zero =>
    simp only [pow_zero, mul_one, one_smul, tsub_self]
    refine ⟨ht, i, hi, ?_⟩
    rw [transition_zero t hi.ne]
    simpa [Control] using w.gauss_one (fun _ : σ => R⁻¹)
  | succ l ih =>
    rw [pow_succ (K^28), ← mul_assoc, pow_succ' 2, mul_smul]
    obtain ⟨hb,j,hj,hc⟩ := ih
    obtain ⟨k,hk⟩ := X.exists_peak w ((2 : ℕ) • ((2 ^ l : ℕ) • t)).base
    refine ⟨?_, k, hk, ?_⟩
    · rw [two_smul]
      exact hb.add hb hK
    · rw [transition_succ t l hi.ne hj.ne k, series_inv_mul, series_inv_pow]
      have hle : R * (K^28)^l ≤ R * (K^28)^l * K^28 :=
        le_mul_of_one_le_right hb.pos.le (one_le_pow₀ hK.one)
      refine (((hc.relax hb.pos hle).pow 4).mul (hb.step hj hk hK)).mono ?_
      rw [← pow_mul (K^6), ← pow_succ]
      apply pow_le_pow_right₀ (one_le_pow₀ hK.one)
      have : 0 < 4 ^ l := by positivity
      rw [pow_succ]
      omega

end SAV.MX.PeakBound
