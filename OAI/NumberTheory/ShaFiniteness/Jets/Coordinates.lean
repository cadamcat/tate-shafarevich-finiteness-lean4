-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Disk
public import OAI.NumberTheory.RankCircuits.EC.Parameter

/-!
## Local coordinate bounds

Constants in these uniform estimates are deliberately loose; what matters for
jet bounds is exponential dependence on jet orders and integrality whenever
all inputs cost 1.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Filter

variable {E : Geo} {w : World} {P Q : Pt} {M : ℝ}

lemma x_upper (E : Geo) (w : World) (P) :
    w.v ((x E).eval P) * E.rho w P ^ 2 ≤ E.slack w ^ 3 := by
  rw [eval_x]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v w) (Theta.x E.T P)
   let q3 := Model.rho E.toModel w P
   let q4 := Geo.slack E w
   let q5 : ℝ := Tropic.Op.pow Mist.kit q3 2
   let q6 := Real.log q2
   let q7 : ℝ := Tropic.Op.mul Mist.kit q2 q5
   let q8 := Real.log q7
   let q9 : ℝ := Tropic.Op.pow Mist.kit q4 3
   let q10 : ℝ := Tropic.Op.sub Mist.kit q8 (Real.log q9)
   let q11 := E.delta w P
   let q12 : ℝ := Tropic.Op.pow Mist.kit q11 2
   let q13 : ℝ := Tropic.Op.mul Mist.kit q12 q2
   let q14 : ℝ := Tropic.Op.mul Mist.kit q4 q11
   have q15 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h =>
                                               q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11))
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q14))))) }) 2 q6 55 rfl rfl
   have q16 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h =>
                                               q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11))
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q14))))) }) 0 (Real.log q5) 55 rfl rfl
   have q17 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h =>
                                               q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11))
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q14))))) }) 3 (Tropic.Op.add Mist.kit q6 (Real.log q5)) 55 rfl rfl
   have q18 := @Eq.refl ℝ (Tropic.Op.add Mist.kit q6 (Real.log q5))
   have q19 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h =>
                                               q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11))
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q14))))) }) 4 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) 55 rfl rfl
   have q20 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h =>
                                               q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11))
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q14))))) }) 5 q8 55 rfl rfl
   have q21 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8
   have q22 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q17 q21)
   have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q18) _ q22
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 55 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 55 rfl rfl) 1 2 (@Mist.Rule.log_pow q3 2))) _ q23
   have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 8 q10 55 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 55 rfl rfl) _ _ q20 (Tropic.Op.subRow Mist.kit q8 (Real.log q9))
   have q26 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h =>
                                               q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11))
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q14))))) }) 9 (Real.log q12) 55 rfl rfl
   have q27 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h =>
                                               q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11))
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q14))))) }) 10 (Real.log q11) 55 rfl rfl
   have q28 := Tropic.Lin.rscale _ _ _ _ q26 _ _ q27 _ _ (Mist.Rule.log_pow q11 2)
   have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q28
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 55 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 55 rfl rfl) 1 3 (@Mist.Rule.log_pow q4 3)) _ q29
   have q31 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ q26 q6 _ q15 _ _ (@Tropic.spot_intro _ _ 11 _ 55 rfl rfl) rfl)
   have q32 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h =>
                                               q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11))
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q14))))) }) 12 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) 55 rfl rfl
   have q33 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h =>
                                               q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11))
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q14))))) }) 13 (Real.log q13) 55 rfl rfl
   have q34 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h =>
                                               q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11))
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q14))))) }) 11 (Tropic.Op.add Mist.kit (Real.log q12) q6) 55 rfl rfl
   have q35 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)
   have q36 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h =>
                                               q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11))
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q14))))) }) 14 (Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) 55 rfl rfl
   have q37 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h =>
                                               q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11))
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q14))))) }) 7 (Real.log q4) 55 rfl rfl
   have q38 := Tropic.Op.subRow Mist.kit (Real.log q13) (Real.log q4)
   have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q32 _ _ q33 _ _ q34 q35) _ (Tropic.Lin.radd _ _ _ _ q36 _ _ q37 _ _ q33 q38)
   have q40 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h =>
                                               q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11))
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q14))))) }) 16 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) 55 rfl rfl
   have q41 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h =>
                                               q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11))
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q14))))) }) 17 (Real.log q14) 55 rfl rfl
   have q42 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h =>
                                               q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11))
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q14))))) }) 15 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) 55 rfl rfl
   have q43 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)
   have q44 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q40 _ _ q41 _ _ q42 q43)
   have q45 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h =>
                                               q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11))
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q14))))) }) 18 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14)) 55 rfl rfl
   have q46 := Tropic.spot_intro Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h =>
                                               q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9
     (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11))
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q14))))) }) 1 (Real.log q3) 55 rfl rfl
   have q47 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q14)
   have q48 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q45 _ _ q41 _ _ q46 q47) 2
   have q49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q44 2) _ q48
   have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ _ _ _ q37 _ _ q27 _ _ (@Tropic.spot_intro _ _ 15 _ 55 rfl rfl) rfl) 2) _ q49
   have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q39) _ q50
   have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q30) _ q51
   let q59 : ℝ := Tropic.Step.one Mist.kit
   have q60 := @Iff.mp (q3 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q59)) (Tropic.Op.leSub Mist.kit q3 q59) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
   have q62 := fun (q58 : ¬Tropic.Good Mist.kit true false q59) => Mist.Rule.bridge_np q3 q59 true q60 q58 (@And.left _ _ (@Model.rho_basic _ w P))
   have q63 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q59 q4)) (Tropic.Op.leSub Mist.kit q59 q4) (And.left (Geo.slack_basic E w))
   have q65 := fun (q57 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q59 q4 true q63 q57 (Classical.byContradiction q62)
   have q66 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q4 q9 1 rfl false) (Classical.byContradiction q65)
   have q78 := Tropic.Step.pow_odd Mist.kit q11 (Tropic.Op.pow Mist.kit q11 3) 1 rfl true
   have q79 := Tropic.Step.pow_zero_link Mist.kit q11 (Tropic.Op.pow Mist.kit q11 3) 2 rfl
   have q83 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q14)) (Tropic.Op.leSub Mist.kit q3 q14) (@And.right _ _ (@Geo.delta_compare E w P))
   have q93 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Theta.x E.T P)
   have q94 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q13) false false (Tropic.Step.pow_even Mist.kit q11 q12 1 rfl) (And.left q93)
   have q97 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q4)) (Tropic.Op.leSub Mist.kit q13 q4) (@And.left _ _ (@Geo.delta_xy E w P))
   have q131 := fun (q1 : (¬q2 * q3 ^ 2 ≤ q4 ^ 3 :)) => have q56 := (fun (q54 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q9)) => have q55 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q9))
     (Tropic.Op.leSub Mist.kit q7 q9) q54 :); (q1 q55 :) :); have q69 := (fun (q67 : ¬Tropic.Good Mist.kit true false q5) => have q68 := (Tropic.Step.prod_sign Mist.kit q2 q5 q7 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     (Tropic.Step.sign_cover _ _ q67) :); (Mist.Rule.bridge_pn q7 q9 false q56 q66 q68 :) :); have q71 := (fun (q53 : Tropic.Good Mist.kit false false q2) => have q70 := (Tropic.Step.prod_sign _ _ _ q7 rfl _ _
     (Tropic.Step.of_zero Mist.kit q2 true q53) (Classical.byContradiction q69) :); (Mist.Rule.bridge_pn q7 q9 false q56 q66 q70 :) :); have q74 := (fun (q72 : Tropic.Good Mist.kit false false q5) =>
     have q73 := (Tropic.Step.prod_sign _ q2 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q5 true q72) :); (Mist.Rule.bridge_pn q7 q9 false q56 q66 q73 :) :);
     have q75 := (Tropic.Step.prod_nz Mist.kit q2 q5 q7 rfl q71 q74 :); have q76 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) false (Mist.Rule.log_mul _ _ _ rfl q75) :);
     have q87 := (fun (q77 : Tropic.Good Mist.kit false false q12) => have q80 := (@Iff.mp (Tropic.Good Mist.kit false false q12) (Tropic.Good Mist.kit false false q11) (Tropic.Step.pow_zero_link Mist.kit q11 q12 1 rfl) q77 :);
     have q81 := (@Iff.mpr (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit q11 3)) (Tropic.Good Mist.kit false false q11) q79 q80 :); have q82 := (Tropic.Step.prod_sign _ _ _ q14 rfl _ _ (Classical.byContradiction q65) (Iff.mp q78
     (Tropic.Step.of_zero _ _ true q81)) :); have q84 := (Tropic.Step.sign_zero Mist.kit q3 (@And.left _ _ (@Model.rho_basic _ w P)) (Mist.Rule.bridge_nn q3 q14 true q83 q82) :); have q85 := (@Iff.mpr (Tropic.Good Mist.kit false false q5)
     (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q5 1 rfl) q84 :); have q86 := (Tropic.Step.prod_sign _ q2 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     (Tropic.Step.of_zero Mist.kit q5 true q85) :); (Mist.Rule.bridge_pn q7 q9 false q56 q66 q86 :) :); have q88 := (Tropic.Step.prod_nz Mist.kit q12 q2 q13 (@Eq.refl ℝ q13) q87 q71 :); have q89 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) true (Mist.Rule.log_mul _ _ _ rfl q88) :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 4))
     (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q19 q76) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q32 q89) :); have q91 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q52) _ q90 :);
     have q96 := (fun (q92 : Tropic.Good Mist.kit true true q13) => Tropic.Step.prod_nz Mist.kit q12 q2 q13 (@Eq.refl ℝ q13) q87 q71 (Tropic.Step.sign_zero _ _ q94 q92) :); have q98 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q36
     (Mist.Rule.bridge_lr q13 q4 false q97 q96) :); have q106 := (fun (q99 : Tropic.Good Mist.kit false false q4) => have q100 := (@Iff.mpr (Tropic.Good Mist.kit false false q9) (Tropic.Good Mist.kit false false q4)
     (Tropic.Step.pow_zero_link Mist.kit q4 q9 2 rfl) q99 :); have q101 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q4 q9 1 rfl true) (Tropic.Step.of_zero Mist.kit q9 true q100) :); have q102 := (Mist.Rule.bridge_nn q3 q59 true q60
     (Mist.Rule.bridge_nn q59 q4 true q63 q101) :); have q103 := (Tropic.Step.sign_zero Mist.kit q3 (@And.left _ _ (@Model.rho_basic _ w P)) q102 :); have q104 := (@Iff.mpr (Tropic.Good Mist.kit false false q5)
     (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q5 1 rfl) q103 :); have q105 := (Tropic.Step.prod_sign Mist.kit q2 q5 q7 (@Eq.refl ℝ q7) false true (And.left q93)
     (Tropic.Step.of_zero Mist.kit q5 true q104) :); (Mist.Rule.bridge_pn q7 q9 false q56 q66 q105 :) :); have q112 := (fun (q107 : Tropic.Good Mist.kit false false q11) => have q108 := (Tropic.Step.prod_sign _ _ _ q14 rfl _ _
     (Classical.byContradiction q65) (@Iff.mp _ _ q78 (@Tropic.Step.of_zero _ _ _ (@Iff.mpr _ _ q79 q107))) :); have q109 := (Tropic.Step.sign_zero Mist.kit q3 (@And.left _ _ (@Model.rho_basic _ w P))
     (Mist.Rule.bridge_nn q3 q14 true q83 q108) :); have q110 := (@Iff.mpr (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q5 1 rfl) q109 :);
     have q111 := (Tropic.Step.prod_sign Mist.kit q2 q5 q7 (@Eq.refl ℝ q7) false true (And.left q93) (Tropic.Step.of_zero Mist.kit q5 true q110) :); (Mist.Rule.bridge_pn q7 q9 false q56 q66 q111 :) :);
     have q113 := (Tropic.Step.prod_nz Mist.kit q4 q11 q14 rfl q106 q112 :); have q114 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) false
     (Mist.Rule.log_mul _ _ _ rfl q113) :); have q115 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q40 q114) 2 :); have q120 := (fun (q116 : Tropic.Good Mist.kit true true q3) =>
     have q117 := (Tropic.Step.sign_zero Mist.kit q3 (@And.left _ _ (@Model.rho_basic _ w P)) q116 :); have q118 := (@Iff.mpr (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false q3)
     (Tropic.Step.pow_zero_link Mist.kit q3 q5 1 rfl) q117 :); have q119 := (Tropic.Step.prod_sign Mist.kit q2 q5 q7 (@Eq.refl ℝ q7) false true (And.left q93) (Tropic.Step.of_zero Mist.kit q5 true q118) :);
     (Mist.Rule.bridge_pn q7 q9 false q56 q66 q119 :) :); have q121 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q45 (Mist.Rule.bridge_lr q3 q14 false q83 q120) :); have q122 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 55 18))) q121 2 :); have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))) q98 _ (Tropic.Lin.plus _ _ _ _ _ q115 _ q122) :); have q129 := (fun (q124 : Tropic.Good Mist.kit true true q9) =>
     have q125 := (Mist.Rule.bridge_nn q59 q4 true q63 (@Iff.mp _ _ (Tropic.Step.pow_odd Mist.kit q4 q9 1 rfl true) q124) :); have q126 := (Tropic.Step.sign_zero Mist.kit q3 (@And.left _ _ (@Model.rho_basic _ w P))
     (Mist.Rule.bridge_nn q3 q59 true q60 q125) :); have q127 := (@Iff.mpr (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q5 1 rfl) q126 :);
     have q128 := (Tropic.Step.prod_sign Mist.kit q2 q5 q7 (@Eq.refl ℝ q7) false true (And.left q93) (Tropic.Step.of_zero Mist.kit q5 true q127) :); (Mist.Rule.bridge_pn q7 q9 false q56 q66 q128 :) :);
     (Tropic.Lin.finish Mist.kit ({ base := 55, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => q6)
                                      fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) fun h => q8)
                                      (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => q10)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h =>
        Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13))
        fun h => Real.log q13))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q4)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 16
        (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
        (Real.log q14))))) }) true q10 true (Tropic.Pack.spot (Nat.pow 55 8)) (@Tropic.spot_intro _ _ 8 _ 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 55 2)) (Tropic.Pack.spot (Nat.pow 55 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 4)) (Tropic.Pack.spot (Nat.pow 55 5)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 7)) 3)))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 8)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))) (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 55 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 10)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.Pack.spot (Nat.pow 55 13)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))))))
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 7)) (Tropic.Pack.spot (Nat.pow 55 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) 2) (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot (Nat.pow 55 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15))))) 2) (Tropic.Pack.times
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 18)) (Tropic.Pack.spot (Nat.pow 55 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))) 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 4))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 16)) 2) (Tropic.Pack.times
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 18))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q91 _ q123) 0 (@Tropic.checked _ _ _ 55 rfl rfl) (Mist.Rule.bridge_s q7 q9 false q56 q129) :)
   exact Classical.byContradiction q131)

lemma y_upper (E : Geo) (w : World) (P) :
    w.v ((y E).eval P) * E.rho w P ^ 3 ≤ E.slack w ^ 8 := by
  rw [eval_y]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v w) (Theta.y E.T P)
   let q3 := Model.rho E.toModel w P
   let q4 := Geo.slack E w
   let q5 : ℝ := Tropic.Op.pow Mist.kit q3 3
   let q6 := Real.log q2
   let q7 : ℝ := Tropic.Op.mul Mist.kit q2 q5
   let q8 := Real.log q7
   let q9 : ℝ := Tropic.Op.pow Mist.kit q4 8
   let q10 : ℝ := Tropic.Op.sub Mist.kit q8 (Real.log q9)
   let q11 := E.delta w P
   let q12 : ℝ := Tropic.Op.pow Mist.kit q11 3
   let q13 : ℝ := Tropic.Op.mul Mist.kit q12 q2
   let q14 : ℝ := Tropic.Op.mul Mist.kit q4 q11
   have q15 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 2 q6 79 rfl rfl
   have q16 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 0 (Real.log q5) 79 rfl rfl
   have q17 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 3 (Tropic.Op.add Mist.kit q6 (Real.log q5)) 79 rfl rfl
   have q18 := @Eq.refl ℝ (Tropic.Op.add Mist.kit q6 (Real.log q5))
   have q19 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 4 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6
     (Real.log q5)) q8) 79 rfl rfl
   have q20 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 5 q8 79 rfl rfl
   have q21 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8
   have q22 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q17 q21)
   have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q18) _ q22
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 79 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 79 rfl rfl) 1 3 (@Mist.Rule.log_pow q3 3))) _ q23
   have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 8 q10 79 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 79 rfl rfl) _ _ q20 (Tropic.Op.subRow Mist.kit q8 (Real.log q9))
   have q26 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 9 (Real.log q12) 79 rfl rfl
   have q27 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 10 (Real.log q11) 79 rfl rfl
   have q28 := Tropic.Lin.rscale _ _ _ _ q26 _ _ q27 _ _ (Mist.Rule.log_pow q11 3)
   have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q28
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 79 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 79 rfl rfl) 1 8 (@Mist.Rule.log_pow q4 8)) _ q29
   have q31 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 12 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6)
     (Real.log q13)) 79 rfl rfl
   have q32 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 13 (Real.log q13) 79 rfl rfl
   have q33 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 11 (Tropic.Op.add Mist.kit (Real.log q12) q6) 79 rfl rfl
   have q34 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)
   have q35 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 14 (Real.log (Tropic.Op.pow Mist.kit q4 5)) 79 rfl rfl
   have q36 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 7 (Real.log q4) 79 rfl rfl
   have q37 := Tropic.Lin.rscale _ _ _ _ q35 _ _ q36 _ _ (Mist.Rule.log_pow q4 5)
   have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q31 _ _ q32 _ _ q33 q34) _ (Tropic.Lin.rzNeg _ _ _ q37)
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ q26 q6 _ q15 _ _ (@Tropic.spot_intro _ _ 11 _ 79 rfl rfl) rfl)) _ q38
   have q40 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 15 (Tropic.Op.sub Mist.kit (Real.log q13) (Real.log
     (Tropic.Op.pow Mist.kit q4 5))) 79 rfl rfl
   have q41 := Tropic.Op.subRow Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))
   have q42 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ _ _ _ q36 _ _ q27 _ _ (@Tropic.spot_intro _ _ 16 _ 79 rfl rfl) rfl) 3
   have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q40 _ _ q35 _ _ q32 q41) _ q42
   have q44 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 17 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
     (Real.log q11)) (Real.log q14)) 79 rfl rfl
   have q45 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 18 (Real.log q14) 79 rfl rfl
   have q46 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 16 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) 79 rfl rfl
   have q47 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14)
   have q48 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q44 _ _ q45 _ _ q46 q47)
   have q49 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 19 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14)) 79 rfl rfl
   have q50 := Tropic.spot_intro Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                               q6) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6
                                               (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12))))
                                               (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15
     (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q11)) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) 1 (Real.log q3) 79 rfl rfl
   have q51 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q14)
   have q52 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q49 _ _ q45 _ _ q50 q51) 3
   have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q48 3) _ q52
   have q54 := Tropic.Lin.rzPlus _ _ _ q39 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q53)
   have q55 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q30) _ q54
   have q60 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q3 q5 1 rfl false) (@And.left _ _ (@Model.rho_basic _ w P))
   let q67 : ℝ := Tropic.Step.one Mist.kit
   have q68 := @Iff.mp (q3 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q67)) (Tropic.Op.leSub Mist.kit q3 q67) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
   have q70 := fun (q66 : ¬Tropic.Good Mist.kit true false q67) => Mist.Rule.bridge_np q3 q67 true q68 q66 (@And.left _ _ (@Model.rho_basic _ w P))
   have q71 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q67 q4)) (Tropic.Op.leSub Mist.kit q67 q4) (And.left (Geo.slack_basic E w))
   have q73 := fun (q65 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q67 q4 true q71 q65 (Classical.byContradiction q70)
   have q76 := Tropic.Op.leSub Mist.kit q11 (Tropic.Op.mul Mist.kit q4 q3)
   have q77 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 (Tropic.Op.mul Mist.kit q4 q3))) q76 (And.left (Geo.delta_compare E w P))
   have q80 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q14)) (Tropic.Op.leSub Mist.kit q3 q14) (@And.right _ _ (Geo.delta_compare E w P))
   have q106 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Theta.y E.T P)
   have q110 := Tropic.Op.leSub Mist.kit q13 (Tropic.Op.pow Mist.kit q4 5)
   have q111 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 (Tropic.Op.pow Mist.kit q4 5))) q110 (@And.right _ _ (@Geo.delta_xy E w P))
   have q114 := Tropic.Step.pow_odd Mist.kit q4 (Tropic.Op.pow Mist.kit q4 5) 2 rfl true
   have q115 := Tropic.Step.pow_zero_link Mist.kit q4 (Tropic.Op.pow Mist.kit q4 5) 4 rfl
   have q151 := fun (q1 : (¬q2 * q3 ^ 3 ≤ q4 ^ 8 :)) => have q59 := (fun (q57 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q9)) => have q58 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q9))
     (Tropic.Op.leSub Mist.kit q7 q9) q57 :); (q1 q58 :) :); have q63 := (fun (q56 : Tropic.Good Mist.kit false false q2) => have q61 := (Tropic.Step.prod_sign _ _ _ q7 (@Eq.refl ℝ q7) _ _ (Tropic.Step.of_zero Mist.kit q2 true q56) q60 :);
     (Mist.Rule.bridge_pn q7 q9 false q59 (Tropic.Step.pow_even Mist.kit q4 q9 4 rfl) q61 :) :); have q84 := (fun (q64 : Tropic.Good Mist.kit false false q5) => have q74 := (@Iff.mp (Tropic.Good Mist.kit false false q5)
     (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q5 2 rfl) q64 :); have q75 := (Tropic.Step.prod_right Mist.kit q4 q3 (Tropic.Op.mul Mist.kit q4 q3) (@Eq.refl ℝ (Tropic.Op.mul Mist.kit q4 q3)) q74 :);
     have q78 := (Mist.Rule.bridge_nn q11 (Tropic.Op.mul Mist.kit q4 q3) true q77 (Tropic.Step.of_zero _ _ true q75) :); have q79 := (Tropic.Step.prod_sign Mist.kit q4 q11 q14 (@Eq.refl ℝ q14) false true
     (Classical.byContradiction q73) q78 :); have q81 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q3 q5 1 rfl true) (Mist.Rule.bridge_nn q3 q14 true q80 q79) :); have q82 := (Tropic.Step.prod_sign _ q2 _ q7 rfl false _ (@And.left _ _
     (@Mist.Abs.basic _ _ _ _)) q81 :); (Mist.Rule.bridge_pn q7 q9 false q59 (Tropic.Step.pow_even Mist.kit q4 q9 4 rfl) q82 :) :); have q85 := (Tropic.Step.prod_nz Mist.kit q2 q5 q7 rfl q63 q84 :); have q86 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) false (Mist.Rule.log_mul _ _ _ rfl q85) :); have q93 := (fun (q87 : Tropic.Good Mist.kit false false q12) => have q88 := (Iff.mp
     (Tropic.Step.pow_odd Mist.kit q11 q12 1 rfl true) (Tropic.Step.of_zero Mist.kit q12 true q87) :); have q89 := (Tropic.Step.prod_sign _ _ _ q14 (@Eq.refl ℝ q14) _ _ (Classical.byContradiction q73) q88 :); have q90 := (Iff.mpr
     (Tropic.Step.pow_odd Mist.kit q3 q5 1 rfl true) (Mist.Rule.bridge_nn q3 q14 true q80 q89) :); have q91 := (Tropic.Step.prod_sign _ q2 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q90 :);
     (Mist.Rule.bridge_pn q7 q9 false q59 (Tropic.Step.pow_even Mist.kit q4 q9 4 rfl) q91 :) :); have q94 := (Tropic.Step.prod_nz Mist.kit q12 q2 q13 (@Eq.refl ℝ q13) q93 q63 :); have q95 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13)) true (Mist.Rule.log_mul _ _ _ rfl q94) :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 79 4))
     (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q19 q86) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 12))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q31 q95) :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q55) _ q96 :);
     have q105 := (fun (q99 : ¬Tropic.Good Mist.kit true false q12) => have q100 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q11 q12 1 rfl true) (Tropic.Step.sign_cover _ _ q99) :); have q101 := (Tropic.Step.prod_sign _ _ _ q14
     (@Eq.refl ℝ q14) _ _ (Classical.byContradiction q73) q100 :); have q102 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q3 q5 1 rfl true) (Mist.Rule.bridge_nn q3 q14 true q80 q101) :);
     have q103 := (Tropic.Step.prod_sign _ q2 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q102 :); (Mist.Rule.bridge_pn q7 q9 false q59 (Tropic.Step.pow_even Mist.kit q4 q9 4 rfl) q103 :) :);
     have q107 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q13) _ false (Classical.byContradiction q105) (And.left q106) :); have q109 := (fun (q98 : Tropic.Good Mist.kit true true q13) => Tropic.Step.prod_nz Mist.kit q12 q2 q13
     (@Eq.refl ℝ q13) q93 q63 (Tropic.Step.sign_zero _ _ q107 q98) :); have q112 := (Mist.Rule.bridge_lr q13 (Tropic.Op.pow Mist.kit q4 5) false q111 q109 :); have q121 := (fun (q113 : Tropic.Good Mist.kit false false q4) =>
     have q116 := (@Iff.mpr (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit q4 5)) (Tropic.Good Mist.kit false false q4) q115 q113 :); have q117 := (Mist.Rule.bridge_nn q67 q4 true q71 (Iff.mp q114
     (Tropic.Step.of_zero _ _ true q116)) :); have q118 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q3 q5 1 rfl true) (Mist.Rule.bridge_nn q3 q67 true q68 q117) :); have q119 := (Tropic.Step.prod_sign Mist.kit q2 q5 q7
     (@Eq.refl ℝ q7) false true (And.left q106) q118 :); (Mist.Rule.bridge_pn q7 q9 false q59 (Tropic.Step.pow_even Mist.kit q4 q9 4 rfl) q119 :) :); have q129 := (fun (q122 : Tropic.Good Mist.kit false false q11) => have q123 := (@Iff.mpr
     (Tropic.Good Mist.kit false false q12) (Tropic.Good Mist.kit false false q11) (Tropic.Step.pow_zero_link Mist.kit q11 q12 2 rfl) q122 :); have q124 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q11 q12 1 rfl true)
     (Tropic.Step.of_zero Mist.kit q12 true q123) :); have q125 := (Tropic.Step.prod_sign _ _ _ q14 rfl _ _ (Classical.byContradiction q73) q124 :); have q126 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q3 q5 1 rfl true)
     (Mist.Rule.bridge_nn q3 q14 true q80 q125) :); have q127 := (Tropic.Step.prod_sign Mist.kit q2 q5 q7 (@Eq.refl ℝ q7) false true (And.left q106) q126 :); (Mist.Rule.bridge_pn q7 q9 false q59
     (Tropic.Step.pow_even Mist.kit q4 q9 4 rfl) q127 :) :); have q130 := (Tropic.Step.prod_nz Mist.kit q4 q11 q14 rfl q121 q129 :); have q131 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
     (Real.log q11)) (Real.log q14)) false (Mist.Rule.log_mul _ _ _ rfl q130) :); have q132 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 79 17)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q44 q131) 3 :); have q137 := (fun
     (q133 : Tropic.Good Mist.kit true true q3) => have q134 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q3 q5 1 rfl true) q133 :); have q135 := (Tropic.Step.prod_sign Mist.kit q2 q5 q7 (@Eq.refl ℝ q7) false true (And.left q106) q134 :);
     (Mist.Rule.bridge_pn q7 q9 false q59 (Tropic.Step.pow_even Mist.kit q4 q9 4 rfl) q135 :) :); have q138 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q49 (Mist.Rule.bridge_lr q3 q14 false q80 q137) :);
     have q139 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 19))) q138 3 :); have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 15)))
     (Tropic.Lin.ofGood _ _ true q10 true _ _ q40 q112) _ (Tropic.Lin.plus _ _ _ _ _ q132 _ q139) :); have q149 := (fun (q141 : Tropic.Good Mist.kit true true q9) => have q142 := (Tropic.Step.sign_zero _ _
     (Tropic.Step.pow_even Mist.kit q4 q9 4 rfl) q141 :); have q143 := (@Iff.mp (Tropic.Good Mist.kit false false q9) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q9 7 rfl) q142 :); have q144 := (@Iff.mpr
     (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit q4 5)) (Tropic.Good Mist.kit false false q4) q115 q143 :); have q145 := (Mist.Rule.bridge_nn q67 q4 true q71 (Iff.mp q114 (Tropic.Step.of_zero _ _ true q144)) :);
     have q146 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q3 q5 1 rfl true) (Mist.Rule.bridge_nn q3 q67 true q68 q145) :); have q147 := (Tropic.Step.prod_sign Mist.kit q2 q5 q7 (@Eq.refl ℝ q7) false true (And.left q106) q146 :);
     (Mist.Rule.bridge_pn q7 q9 false q59 (Tropic.Step.pow_even Mist.kit q4 q9 4 rfl) q147 :) :);
     (Tropic.Lin.finish Mist.kit ({ base := 79, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => q6)
                                      (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                      (fun h => q8) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Real.log q12)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
        (Tropic.fork Mist.kit 10 (fun h => Real.log q11) fun h => Tropic.Op.add Mist.kit (Real.log q12) q6) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) q6) (Real.log q13))
        (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h => Real.log (Tropic.Op.pow Mist.kit q4 5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log
        (Tropic.Op.pow Mist.kit q4 5))) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q11)) (Real.log q14))
        (Tropic.fork Mist.kit 18 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q14))))) }) true q10 true (Tropic.Pack.spot (Nat.pow 79 8)) (@Tropic.spot_intro _ _ 8 _ 79 rfl rfl) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 79 1)) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 2)) (Tropic.Pack.spot (Nat.pow 79 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 3)))) (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 4)) (Tropic.Pack.spot (Nat.pow 79 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 79 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 7)) 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 8))
        (Tropic.Pack.spot (Nat.pow 79 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 5))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 79 10)) 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 9)) (Tropic.Pack.spot (Nat.pow 79 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 79 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 12)) (Tropic.Pack.spot (Nat.pow 79 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 11)))) (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 7)) 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 79 15)) (Tropic.Pack.spot (Nat.pow 79 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 13)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 7)) (Tropic.Pack.spot
        (Nat.pow 79 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 16)))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 17)) (Tropic.Pack.spot
        (Nat.pow 79 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 16))))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 19)) (Tropic.Pack.spot (Nat.pow 79 18))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 79 1)))) 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 15)))
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 17)) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 19))) 3)))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q140) 0 (@Tropic.checked _ _ _ 79 rfl rfl)
        (Mist.Rule.bridge_s q7 q9 false q59 q149) :)
   exact Classical.byContradiction q151)

lemma x_lower (hne : P ≠ 0) (hp : E.rho w P * E.slack w ^ 32 < 1) :
    1 ≤ w.v ((x E).eval P) * E.rho w P ^ 2 * E.slack w ^ 3 := by
  rw [eval_x]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v w) (Theta.x E.T P)
   let q3 := Model.rho E.toModel w P
   let q4 := Geo.slack E w
   let q5 : ℝ := Tropic.Op.pow Mist.kit q3 2
   let q6 := Real.log q2
   let q7 : ℝ := Tropic.Op.mul Mist.kit q2 q5
   let q8 := Real.log q7
   let q9 : ℝ := Tropic.Op.pow Mist.kit q4 3
   let q10 : ℝ := Tropic.Op.mul Mist.kit q7 q9
   let q11 := Real.log q10
   let q12 : ℝ := Tropic.Step.one Mist.kit
   let q13 : ℝ := Tropic.Op.sub Mist.kit (Real.log q12) q11
   let q14 := E.delta w P
   let q15 : ℝ := Tropic.Op.pow Mist.kit q14 2
   let q16 : ℝ := Tropic.Op.sup Mist.kit q12 q2
   let q17 := Real.log q16
   let q18 : ℝ := Tropic.Op.mul Mist.kit q15 q16
   let q19 : ℝ := Tropic.Op.mul Mist.kit q4 q18
   let q20 : ℝ := Tropic.Op.mul Mist.kit q4 q3
   let q21 : ℝ := Tropic.Op.pow Mist.kit q4 32
   let q22 : ℝ := Tropic.Op.mul Mist.kit q3 q21
   let q23 := Real.log q22
   let q24 : ℝ := Tropic.Op.sub Mist.kit (Real.log q12) q23
   let q25 : ℝ := Tropic.Op.mul Mist.kit q4 q14
   let q26 : (Tropic.Basis Mist.kit) := { base := 1617, env := Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3)
                                            (Tropic.fork Mist.kit 2 (fun h => q6) fun h => Tropic.Op.add Mist.kit q6 (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6
                                            (Real.log q5)) q8) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit q8 (Real.log q9)))))
                                            (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 (Real.log q9)) q11) fun h => q11) (Tropic.fork Mist.kit 11
                                            (fun h => q13) (Tropic.fork Mist.kit 12 (fun h => Real.log q12) fun h => Real.log q15))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Real.log q14) fun h =>
                                            Tropic.Op.sub Mist.kit q17 q6) (Tropic.fork Mist.kit 16 (fun h => q17) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) q17) fun h => Tropic.Op.sub Mist.kit
                                            (Tropic.Op.add Mist.kit (Real.log q15) q17) (Real.log q18)))))) (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 19 (fun h => Real.log q18) fun h =>
     Tropic.Op.add Mist.kit (Real.log q4) (Real.log q18)) (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q18)) (Real.log q19)) fun h => Real.log q19)) (Tropic.fork Mist.kit 24
     (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q19)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q3)) (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q4) (Real.log q3)) (Real.log q20)) (Tropic.fork Mist.kit 26 (fun h => Real.log q20) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q20))))) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28
     (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q21)) (Tropic.fork Mist.kit 30 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q21)) q23) (Tropic.fork Mist.kit 31
     (fun h => q23) fun h => q24))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 33 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q14)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q14))
     (Real.log q25)) (Tropic.fork Mist.kit 35 (fun h => Real.log q25) (Tropic.fork Mist.kit 36 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q25)) fun h => Tropic.Op.sub Mist.kit q17 (Real.log q12)))))) }
   have q27 := Tropic.spot_intro Mist.kit q26 0 (Real.log q5) 1617 rfl rfl
   have q28 := Tropic.spot_intro Mist.kit q26 1 (Real.log q3) 1617 rfl rfl
   have q29 := Tropic.Lin.rscale _ _ _ _ q27 _ _ q28 _ _ (Mist.Rule.log_pow q3 2)
   have q30 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q26 q6 _ (@Tropic.spot_intro _ q26 2 q6 1617 rfl rfl) _ _ q27 _ _ (@Tropic.spot_intro _ q26 3 _ 1617 rfl rfl) rfl)
   have q31 := Tropic.spot_intro Mist.kit q26 6 (Real.log q9) 1617 rfl rfl
   have q32 := Tropic.spot_intro Mist.kit q26 7 (Real.log q4) 1617 rfl rfl
   have q33 := Tropic.Lin.rscale _ _ _ _ q31 _ _ q32 _ _ (Mist.Rule.log_pow q4 3)
   have q34 := Tropic.spot_intro Mist.kit q26 4 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) 1617 rfl rfl
   have q35 := Tropic.spot_intro Mist.kit q26 3 (Tropic.Op.add Mist.kit q6 (Real.log q5)) 1617 rfl rfl
   have q36 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8
   have q37 := Tropic.Lin.radd _ _ _ _ q34 _ _ (Tropic.spot_intro Mist.kit q26 5 q8 1617 rfl rfl) _ _ q35 q36
   have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q29 _ q30) _ (Tropic.Lin.rzPlus _ _ _ q37 _ q33)
   have q39 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q26 q8 _ (Tropic.spot_intro Mist.kit q26 5 q8 1617 rfl rfl) _ _ q31 _ _ (@Tropic.spot_intro _ q26 8 _ 1617 rfl rfl) rfl)
   have q40 := Tropic.spot_intro Mist.kit q26 10 q11 1617 rfl rfl
   have q41 := Tropic.spot_intro Mist.kit q26 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 (Real.log q9)) q11) 1617 rfl rfl
   have q42 := Tropic.spot_intro Mist.kit q26 8 (Tropic.Op.add Mist.kit q8 (Real.log q9)) 1617 rfl rfl
   have q43 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q8 (Real.log q9)) q11
   have q44 := Tropic.Lin.rzPlus _ _ _ q39 _ (Tropic.Lin.radd _ _ _ _ q41 _ _ q40 _ _ q42 q43)
   have q45 := Tropic.spot_intro Mist.kit q26 11 q13 1617 rfl rfl
   have q46 := Tropic.spot_intro Mist.kit q26 12 (Real.log q12) 1617 rfl rfl
   have q47 := Tropic.Lin.radd _ _ _ _ q45 _ _ q40 _ _ q46 (Tropic.Op.subRow Mist.kit (Real.log q12) q11)
   have q48 := Tropic.spot_intro Mist.kit q26 13 (Real.log q15) 1617 rfl rfl
   have q49 := Tropic.spot_intro Mist.kit q26 14 (Real.log q14) 1617 rfl rfl
   have q50 := Tropic.Lin.rscale _ _ _ _ q48 _ _ q49 _ _ (Mist.Rule.log_pow q14 2)
   have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q47) _ (Tropic.Lin.rzNeg _ _ _ q50)
   have q52 := Tropic.Lin.rzPlus _ _ _ q38 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q51)
   have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 18 _ 1617 rfl rfl) _ _ (@Tropic.spot_intro _ q26 19 _ 1617 rfl rfl) _ _ (@Tropic.spot_intro _ q26 17 _ 1617 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.radd _ q26 _ _ q32 _ _ (@Tropic.spot_intro _ q26 19 _ 1617 rfl rfl) _ _ (@Tropic.spot_intro _ q26 20 _ 1617 rfl rfl) rfl)
   have q54 := Tropic.spot_intro Mist.kit q26 16 q17 1617 rfl rfl
   have q55 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q26 15 _ 1617 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q26 2 q6 1617 rfl rfl) _ _ q54 (Tropic.Op.subRow Mist.kit q17 q6)
   have q56 := Tropic.Lin.radd _ _ _ _ q48 _ _ q54 _ _ (@Tropic.spot_intro _ q26 17 _ 1617 rfl rfl) rfl
   have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q55 _ q56) _ q53
   have q58 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 21 _ 1617 rfl rfl) _ _ (@Tropic.spot_intro _ q26 22 _ 1617 rfl rfl) _ _ (@Tropic.spot_intro _ q26 20 _ 1617 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q59 := Tropic.spot_intro Mist.kit q26 23 (Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q19)) 1617 rfl rfl
   have q60 := Tropic.spot_intro Mist.kit q26 22 (Real.log q19) 1617 rfl rfl
   have q61 := Tropic.Op.subRow Mist.kit (Real.log q12) (Real.log q19)
   have q62 := Tropic.Lin.rzPlus _ _ _ q58 _ (Tropic.Lin.radd _ _ _ _ q59 _ _ q60 _ _ q46 q61)
   have q63 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 25 _ 1617 rfl rfl) _ _ (@Tropic.spot_intro _ q26 26 _ 1617 rfl rfl) _ _ (@Tropic.spot_intro _ q26 24 _ 1617 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) 2
   have q64 := Tropic.spot_intro Mist.kit q26 27 (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q20)) 1617 rfl rfl
   have q65 := Tropic.spot_intro Mist.kit q26 26 (Real.log q20) 1617 rfl rfl
   have q66 := Tropic.Op.subRow Mist.kit (Real.log q14) (Real.log q20)
   have q67 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q64 _ _ q65 _ _ q49 q66) 2
   have q68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q26 _ (@Tropic.Lin.radd _ q26 _ _ q32 _ _ q28 _ _ (@Tropic.spot_intro _ q26 24 _ 1617 rfl rfl) rfl) 2) _ (Tropic.Lin.rzPlus _ _ _ q63 _ q67)
   have q69 := Tropic.Lin.rzPlus _ _ _ q57 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q68)
   have q70 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q69)
   have q72 := Tropic.spot_intro Mist.kit q26 32 q24 1617 rfl rfl
   have q73 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ q28 _ _ (@Tropic.spot_intro _ q26 28 _ 1617 rfl rfl) _ _ (@Tropic.spot_intro _ q26 29 _ 1617 rfl rfl) rfl)) 4
   have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q26 _ (@Tropic.Lin.rscale _ q26 _ _ (@Tropic.spot_intro _ q26 28 _ 1617 rfl rfl) _ _ q32 1 32 (@Mist.Rule.log_pow q4 32)) 4) _ q73
   have q75 := Tropic.spot_intro Mist.kit q26 31 q23 1617 rfl rfl
   have q76 := Tropic.Lin.radd _ _ _ _ q72 _ _ q75 _ _ q46 (Tropic.Op.subRow Mist.kit (Real.log q12) q23)
   have q77 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q76) 4
   have q78 := Tropic.spot_intro Mist.kit q26 30 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q21)) q23) 1617 rfl rfl
   have q79 := Tropic.spot_intro Mist.kit q26 29 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q21)) 1617 rfl rfl
   have q80 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q21)) q23
   have q81 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q78 _ _ q75 _ _ q79 q80) 4
   have q82 := Tropic.Lin.rzPlus _ _ _ q74 _ (Tropic.Lin.rzPlus _ _ _ q81 _ q77)
   have q83 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 18 _ 1617 rfl rfl) _ _ (@Tropic.spot_intro _ q26 19 _ 1617 rfl rfl) _ _ (@Tropic.spot_intro _ q26 17 _ 1617 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) 2
   have q84 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q26 _ q56 2) _ q83
   have q85 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q26 _ (@Tropic.Lin.rzTimes _ q26 _ (Tropic.Lin.rzNeg _ _ _ q50) 2) _ (@Tropic.Lin.rzTimes _ q26 _ q55 2)) _ q84
   have q86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q26 _ (@Tropic.Lin.radd _ q26 _ _ q32 _ _ (@Tropic.spot_intro _ q26 19 _ 1617 rfl rfl) _ _ (@Tropic.spot_intro _ q26 20 _ 1617 rfl rfl) rfl) 2) _
     (@Tropic.Lin.rzTimes _ q26 _ q58 2)
   have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q26 _ (Tropic.Lin.radd _ _ _ _ q59 _ _ q60 _ _ q46 q61) 2) _ (@Tropic.Lin.rzTimes _ q26 _ (@Tropic.Lin.radd _ q26 _ _ q32 _ _ q28 _ _
     (@Tropic.spot_intro _ q26 24 _ 1617 rfl rfl) rfl) 65)
   have q88 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 25 _ 1617 rfl rfl) _ _ q65 _ _ (@Tropic.spot_intro _ q26 24 _ 1617 rfl rfl) (@Tropic.Op.subRow _ _ _))) 65
   have q89 := Tropic.Lin.rzPlus _ _ _ q88 _ (@Tropic.Lin.rzTimes _ q26 _ (Tropic.Lin.radd _ _ _ _ q64 _ _ q65 _ _ q49 q66) 65)
   have q90 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 34 _ 1617 rfl rfl) _ _ (@Tropic.spot_intro _ q26 35 _ 1617 rfl rfl) _ _ (@Tropic.spot_intro _ q26 33 _ 1617 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) 61
   have q91 := Tropic.spot_intro Mist.kit q26 36 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q25)) 1617 rfl rfl
   have q92 := Tropic.spot_intro Mist.kit q26 35 (Real.log q25) 1617 rfl rfl
   have q93 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q25)
   have q94 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q91 _ _ q92 _ _ q28 q93) 61
   have q95 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q26 _ (@Tropic.Lin.radd _ q26 _ _ q32 _ _ q49 _ _ (@Tropic.spot_intro _ q26 33 _ 1617 rfl rfl) rfl) 61) _ (Tropic.Lin.rzPlus _ _ _ q90 _ q94)
   have q96 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q86 _ q87) _ (Tropic.Lin.rzPlus _ _ _ q89 _ q95)
   have q97 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q82 _ q85) _ q96
   have q101 := Tropic.Step.of_zero Mist.kit (Real.log q12) true Real.log_one
   have q102 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 12))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q46 q101) 2
   have q109 := fun (q106 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q22)) => have q107 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q22)) (Tropic.Op.leSub Mist.kit q12 q22) q106 :);
     (@Iff.mp (q3 * q4 ^ 32 < 1 :) _ (Tropic.Op.ltNot Mist.kit q22 q12) hp q107 :)
   have q110 := Tropic.Step.prod_sign Mist.kit q3 q21 q22 rfl false false (@And.left _ _ (@Model.rho_basic _ w P)) (Tropic.Step.pow_even Mist.kit q4 q21 16 rfl)
   have q113 := @Iff.mp (q3 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q12)) (Tropic.Op.leSub Mist.kit q3 q12) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
   have q115 := fun (q112 : ¬Tropic.Good Mist.kit true false q12) => Mist.Rule.bridge_np q3 q12 true q113 q112 (@And.left _ _ (@Model.rho_basic _ w P))
   have q116 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q4)) (Tropic.Op.leSub Mist.kit q12 q4) (And.left (Geo.slack_basic E w))
   have q118 := fun (q111 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q12 q4 true q116 q111 (Classical.byContradiction q115)
   have q121 := @Iff.mp (q14 ^ 2 * max 1 q2 ≤ q4 :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q18 q4)) (Tropic.Op.leSub Mist.kit q18 q4) (@And.left _ _ (@Geo.delta_x E w P hne))
   have q123 := @Iff.mp (1 ≤ q4 * (q14 ^ 2 * max 1 q2) :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q19)) (Tropic.Op.leSub Mist.kit q12 q19) (@And.right _ _ (@Geo.delta_x E w P hne))
   have q125 := fun (q105 : Tropic.Good Mist.kit false false q4) => have q119 := (@Iff.mpr (Tropic.Good Mist.kit false false q9) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q9 2 rfl) q105 :);
     have q120 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q4 q9 1 rfl true) (Tropic.Step.of_zero Mist.kit q9 true q119) :); have q122 := (Tropic.Step.prod_sign Mist.kit q4 q18 q19 (@Eq.refl ℝ q19) false true (Classical.byContradiction q118)
     (Mist.Rule.bridge_nn q18 q4 true q121 q120) :); (Mist.Rule.bridge_pn q12 q22 false q109 q110 (Mist.Rule.bridge_nn q12 q19 true q123 q122) :)
   have q128 := Mist.Rule.bridge_nn q16 q2 false (Tropic.Op.maxY Mist.kit q12 q2) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q132 := fun (q126 : Tropic.Good Mist.kit false false q14) => have q127 := (@Iff.mpr (Tropic.Good Mist.kit false false q15) (Tropic.Good Mist.kit false false q14) (Tropic.Step.pow_zero_link Mist.kit q14 q15 1 rfl) q126 :);
     have q129 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero Mist.kit q15 true q127) q128 :); have q130 := (Tropic.Step.prod_sign _ _ _ q19 rfl _ true (Classical.byContradiction q118) q129 :);
     (Mist.Rule.bridge_pn q12 q22 false q109 q110 (Mist.Rule.bridge_nn q12 q19 true q123 q130) :)
   have q134 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q25)) (Tropic.Op.leSub Mist.kit q3 q25) (@And.right _ _ (@Geo.delta_compare E w P))
   have q136 := fun (q133 : ¬Tropic.Good Mist.kit true false q25) => Mist.Rule.bridge_np q3 q25 true q134 q133 (And.left (Model.rho_basic E.toModel w P))
   have q138 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q14 q20)) (Tropic.Op.leSub Mist.kit q14 q20) (@And.left _ _ (@Geo.delta_compare E w P))
   have q142 := fun (q104 : Tropic.Good Mist.kit false false q3) => have q137 := (Tropic.Step.prod_sign _ _ _ q20 rfl _ _ (Classical.byContradiction q118) (Tropic.Step.of_zero Mist.kit q3 true q104) :);
     have q139 := (Tropic.Step.prod_sign Mist.kit q4 q14 q25 (@Eq.refl ℝ q25) false true (Classical.byContradiction q118) (Mist.Rule.bridge_nn q14 q20 true q138 q137) :); have q140 := (Tropic.Step.sign_zero _ _
     (Classical.byContradiction q136) q139 :); (Tropic.Step.prod_nz Mist.kit q4 q14 q25 rfl q125 q132 q140 :)
   have q149 := fun (q143 : Tropic.Good Mist.kit false false q21) => have q144 := (@Iff.mp (Tropic.Good Mist.kit false false q21) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q21 31 rfl) q143 :);
     have q145 := (@Iff.mpr (Tropic.Good Mist.kit false false q9) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q9 2 rfl) q144 :); have q146 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q4 q9 1 rfl true)
     (Tropic.Step.of_zero Mist.kit q9 true q145) :); have q147 := (Tropic.Step.prod_sign Mist.kit q4 q18 q19 (@Eq.refl ℝ q19) false true (Classical.byContradiction q118) (Mist.Rule.bridge_nn q18 q4 true q121 q146) :);
     (Mist.Rule.bridge_pn q12 q22 false q109 q110 (Mist.Rule.bridge_nn q12 q19 true q123 q147) :)
   have q150 := Tropic.Step.prod_nz Mist.kit q3 q21 q22 rfl q142 q149
   have q151 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q21)) q23) true (Mist.Rule.log_mul _ _ _ rfl q150)
   have q152 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 30))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q78 q151) 4
   have q154 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q50) 2
   have q155 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q26 37 _ 1617 rfl rfl) _ _ q46 _ _ q54 (Tropic.Op.subRow Mist.kit q17 (Real.log q12))
   have q156 := Tropic.Lin.rzPlus _ _ _ q154 _ (Tropic.Lin.rzTimes _ _ _ q155 2)
   have q157 := Tropic.Lin.rzPlus _ _ _ q82 _ (Tropic.Lin.rzPlus _ _ _ q156 _ q84)
   have q158 := Tropic.Lin.ofZero _ _ true q24 _ (Tropic.Lin.rzPlus _ _ _ q157 _ q96)
   have q159 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 12))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q46 q101) 4
   have q160 := Mist.Rule.bridge_np q16 q12 false (Tropic.Op.maxX Mist.kit q12 q2) (Mist.Rule.bridge_pn q12 q22 false q109 q110)
   have q168 := fun (q164 : Tropic.Good Mist.kit false false q15) => have q165 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero Mist.kit q15 true q164) q128 :); have q166 := (Tropic.Step.prod_sign _ _ _ q19 rfl _ true
     (Classical.byContradiction q118) q165 :); (Mist.Rule.bridge_pn q12 q22 false q109 q110 (Mist.Rule.bridge_nn q12 q19 true q123 q166) :)
   have q171 := fun (q169 : Tropic.Good Mist.kit false false q16) => Mist.Rule.bridge_np q16 q12 false (Tropic.Op.maxX Mist.kit q12 q2) (Mist.Rule.bridge_pn q12 q22 false q109 q110) (Tropic.Step.of_zero Mist.kit q16 true q169)
   have q172 := Tropic.Step.prod_nz Mist.kit q15 q16 q18 (@Eq.refl ℝ q18) q168 q171
   have q173 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) q17) (Real.log q18)) false (Mist.Rule.log_mul _ _ _ rfl q172)
   have q174 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro _ q26 18 _ 1617 rfl rfl) q173
   have q175 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1617 18)) q174 2
   have q178 := Tropic.spot_intro Mist.kit q26 21 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q18)) (Real.log q19)) 1617 rfl rfl
   have q179 := Tropic.Step.prod_nz Mist.kit q4 q18 q19 rfl q125 q172
   have q180 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q18)) (Real.log q19)) false (Mist.Rule.log_mul _ _ _ rfl q179)
   have q181 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1617 21)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q178 q180) 2
   have q182 := Mist.Rule.bridge_lr q12 q19 false q123 (Mist.Rule.bridge_pn q12 q22 false q109 q110)
   have q183 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 23))) (Tropic.Lin.ofGood _ _ true q24 true _ _ q59 q182) 2
   have q184 := Tropic.spot_intro Mist.kit q26 25 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q3)) (Real.log q20)) 1617 rfl rfl
   have q185 := Tropic.Step.prod_nz Mist.kit q4 q3 q20 rfl q125 q142
   have q186 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q3)) (Real.log q20)) false (Mist.Rule.log_mul _ _ _ rfl q185)
   have q187 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1617 25)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q184 q186) 65
   have q188 := Tropic.Lin.plus _ _ _ _ _ q181 _ (Tropic.Lin.plus _ _ _ _ _ q183 _ q187)
   have q193 := fun (q189 : Tropic.Good Mist.kit true true q14) => have q190 := (Tropic.Step.prod_sign _ _ _ q25 rfl _ _ (Classical.byContradiction q118) q189 :); have q191 := (Tropic.Step.sign_zero _ _
     (Classical.byContradiction q136) q190 :); (Tropic.Step.prod_nz Mist.kit q4 q14 q25 rfl q125 q132 q191 :)
   have q194 := Tropic.Lin.ofGood _ _ true q24 true _ _ q64 (Mist.Rule.bridge_lr q14 q20 false q138 q193)
   have q195 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 27))) q194 65
   have q196 := Tropic.spot_intro Mist.kit q26 34 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q14)) (Real.log q25)) 1617 rfl rfl
   have q197 := Tropic.Step.prod_nz Mist.kit q4 q14 q25 rfl q125 q132
   have q198 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q14)) (Real.log q25)) false (Mist.Rule.log_mul _ _ _ rfl q197)
   have q199 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1617 34)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q196 q198) 61
   have q205 := fun (q200 : Tropic.Good Mist.kit true true q3) => have q201 := (Tropic.Step.prod_sign _ _ _ q20 rfl _ _ (Classical.byContradiction q118) q200 :); have q202 := (Tropic.Step.prod_sign Mist.kit q4 q14 q25
     (@Eq.refl ℝ q25) false true (Classical.byContradiction q118) (Mist.Rule.bridge_nn q14 q20 true q138 q201) :); have q203 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q136) q202 :);
     (Tropic.Step.prod_nz Mist.kit q4 q14 q25 rfl q125 q132 q203 :)
   have q206 := Tropic.Lin.ofGood _ _ true q24 true _ _ q91 (Mist.Rule.bridge_lr q3 q25 false q134 q205)
   have q207 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 36))) q206 61
   have q208 := Tropic.Lin.plus _ _ _ _ _ q195 _ (Tropic.Lin.plus _ _ _ _ _ q199 _ q207)
   have q212 := fun (q210 : Tropic.Good Mist.kit true true q22) => Tropic.Step.prod_nz Mist.kit q3 q21 q22 rfl q142 q149 (Tropic.Step.sign_zero _ _ q110 q210)
   have q214 := fun (q153 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q16 q12)) => have q161 := (Mist.Rule.bridge_lr q16 q12 false (Tropic.Step.of_zero _ _ true q153) q160 :);
     have q162 := (Tropic.Lin.ofGood _ _ true q24 true _ _ (@Tropic.spot_intro _ q26 37 _ 1617 rfl rfl) q161 :); have q163 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 37))) q162 2 :);
     have q176 := (Tropic.Lin.plus _ _ _ _ _ q152 _ (Tropic.Lin.plus _ _ _ _ _ q163 _ q175) :); have q177 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q158 _ q159) _ q176 :); have q209 := (Tropic.Lin.plus _ _ _ _ _ q177 _
     (Tropic.Lin.plus _ _ _ _ _ q188 _ q208) :); (Tropic.Lin.finish Mist.kit q26 true q24 true (Tropic.Pack.spot (Nat.pow 1617 32)) q72 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1617 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                    (Nat.pow 1617 7)) 32))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 1)) (Tropic.Pack.spot (Nat.pow 1617 28)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 29))))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 30))
                                                    (Tropic.Pack.spot (Nat.pow 1617 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 29)))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 1617 32)) (Tropic.Pack.spot (Nat.pow 1617 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 12))))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1617 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1617 14)) 2)))) 2)
                                                    (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 37)) (Tropic.Pack.spot (Nat.pow 1617 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 1617 16)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 13)) (Tropic.Pack.spot (Nat.pow 1617 16)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 17)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 18)) (Tropic.Pack.spot
                                                    (Nat.pow 1617 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 17))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 7)) (Tropic.Pack.spot (Nat.pow 1617 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 20)))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 21)) (Tropic.Pack.spot (Nat.pow 1617 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 20))))) 2))
                                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 23)) (Tropic.Pack.spot (Nat.pow 1617 22))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 1617 12)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 7)) (Tropic.Pack.spot (Nat.pow 1617 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 1617 24)))) 65))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 25))
                                                    (Tropic.Pack.spot (Nat.pow 1617 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 24))))) 65) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 1617 27)) (Tropic.Pack.spot (Nat.pow 1617 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 14)))) 65)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 7)) (Tropic.Pack.spot (Nat.pow 1617 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 33)))) 61) (Tropic.Pack.plus
                                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 34)) (Tropic.Pack.spot (Nat.pow 1617 35))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 1617 33))))) 61) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 36)) (Tropic.Pack.spot (Nat.pow 1617 35))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 1617 1)))) 61)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 12))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 1617 30))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 37))) 2) (Tropic.Pack.times (Tropic.Pack.spot
                                                    (Nat.pow 1617 18)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1617 21)) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 1617 23))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1617 25)) 65))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 1617 27))) 65) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1617 34)) 61) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 1617 36))) 61))))) q209 3 (@Tropic.checked _ q26 _ 1617 rfl rfl) (Mist.Rule.bridge_s q12 q22 false q109 q212) :)
   have q215 := Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q12 q2 q214)
   have q216 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q17 q6) true q215
   have q217 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro _ q26 15 _ 1617 rfl rfl) q216
   have q218 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 15))) q217 2
   have q219 := Tropic.Lin.plus _ _ _ _ _ q152 _ (Tropic.Lin.plus _ _ _ _ _ q218 _ q175)
   have q222 := fun (q71 : Tropic.Good Mist.kit false false q2) => have q98 := (Tropic.Step.of_zero Mist.kit q6 true (Mist.Rule.log_z _ q71) :); have q99 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _
     (Tropic.spot_intro Mist.kit q26 2 q6 1617 rfl rfl) q98 :); have q100 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 2))) q99 2 :); have q103 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q24 _ q97) _ (Tropic.Lin.plus _ _ _ _ _ q100 _ q102) :); have q220 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q103 _ q219) _ (Tropic.Lin.plus _ _ _ _ _ q188 _ q208) :);
     (Tropic.Lin.finish Mist.kit q26 true q24 true (Tropic.Pack.spot (Nat.pow 1617 32)) q72 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1617 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1617 7)) 32))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 1617 1)) (Tropic.Pack.spot (Nat.pow 1617 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 29))))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 1617 30)) (Tropic.Pack.spot (Nat.pow 1617 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 29)))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 32))
        (Tropic.Pack.spot (Nat.pow 1617 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 12))))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 1617 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1617 14)) 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 15)) (Tropic.Pack.spot
        (Nat.pow 1617 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 16)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 13)) (Tropic.Pack.spot (Nat.pow 1617 16)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 17)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 18)) (Tropic.Pack.spot (Nat.pow 1617 19))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 1617 17))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 7)) (Tropic.Pack.spot (Nat.pow 1617 19)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 20)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 21)) (Tropic.Pack.spot (Nat.pow 1617 22))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 1617 20))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 23)) (Tropic.Pack.spot (Nat.pow 1617 22))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 1617 12)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 7)) (Tropic.Pack.spot (Nat.pow 1617 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 24)))) 65))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 25)) (Tropic.Pack.spot (Nat.pow 1617 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 24))))) 65)
        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 27)) (Tropic.Pack.spot (Nat.pow 1617 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 14)))) 65)) (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 7)) (Tropic.Pack.spot (Nat.pow 1617 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 33)))) 61) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 34)) (Tropic.Pack.spot (Nat.pow 1617 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 33))))) 61) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 1617 36)) (Tropic.Pack.spot (Nat.pow 1617 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 1)))) 61)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 1617 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 12))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 30))) 4) (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 15))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1617 18)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 1617 21)) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 23))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1617 25)) 65))) (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 27))) 65) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1617 34)) 61) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 36))) 61))))) q220 3
        (@Tropic.checked _ q26 _ 1617 rfl rfl) (Mist.Rule.bridge_s q12 q22 false q109 q212) :)
   have q229 := fun (q223 : Tropic.Good Mist.kit false false q5) => have q224 := (@Iff.mp (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q5 1 rfl) q223 :);
     have q225 := (Tropic.Step.prod_sign _ _ _ q20 rfl _ _ (Classical.byContradiction q118) (Tropic.Step.of_zero Mist.kit q3 true q224) :); have q226 := (Tropic.Step.prod_sign Mist.kit q4 q14 q25 (@Eq.refl ℝ q25) false true
     (Classical.byContradiction q118) (Mist.Rule.bridge_nn q14 q20 true q138 q225) :); have q227 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q136) q226 :); (Tropic.Step.prod_nz Mist.kit q4 q14 q25 rfl q125 q132 q227 :)
   have q230 := Tropic.Step.prod_nz Mist.kit q2 q5 q7 rfl q222 q229
   have q231 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q5)) q8) true (Mist.Rule.log_mul _ _ _ rfl q230)
   have q232 := Tropic.Lin.plus _ _ _ _ _ q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 4))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q34 q231)
   have q237 := fun (q233 : Tropic.Good Mist.kit false false q9) => have q234 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q4 q9 1 rfl true) (Tropic.Step.of_zero Mist.kit q9 true q233) :); have q235 := (Tropic.Step.prod_sign Mist.kit q4 q18 q19
     (@Eq.refl ℝ q19) false true (Classical.byContradiction q118) (Mist.Rule.bridge_nn q18 q4 true q121 q234) :); (Mist.Rule.bridge_pn q12 q22 false q109 q110 (Mist.Rule.bridge_nn q12 q19 true q123 q235) :)
   have q238 := Tropic.Step.prod_nz Mist.kit q7 q9 q10 (@Eq.refl ℝ q10) q230 q237
   have q239 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 (Real.log q9)) q11) true (Mist.Rule.log_mul _ _ _ rfl q238)
   have q240 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 9))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q41 q239) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 15))) (@Tropic.Lin.ofGood _ q26 _ q13 _ _ _
     (@Tropic.spot_intro _ q26 15 _ 1617 rfl rfl) q216)
   have q241 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1617 18)) (@Tropic.Lin.ofGood _ q26 _ q13 _ _ _ (@Tropic.spot_intro _ q26 18 _ 1617 rfl rfl) q173) (Tropic.Pack.spot (Nat.pow 1617 21))
     (@Tropic.Lin.ofGood _ q26 _ q13 _ _ _ q178 q180)
   have q242 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1617 25)) (@Tropic.Lin.ofGood _ q26 _ q13 _ _ _ q184 q186) 2
   have q243 := Tropic.Lin.ofGood _ _ true q13 true _ _ q64 (Mist.Rule.bridge_lr q14 q20 false q138 q193)
   have q244 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 27))) q243 2
   have q245 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 23))) (Tropic.Lin.ofGood _ _ true q13 true _ _ q59 q182) _ (Tropic.Lin.plus _ _ _ _ _ q242 _ q244)
   have q246 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q232 _ q240) _ (Tropic.Lin.plus _ _ _ _ _ q241 _ q245)
   have q251 := Tropic.Step.prod_sign Mist.kit q2 q5 q7 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.pow_even Mist.kit q3 q5 1 rfl)
   have q252 := Tropic.Step.prod_sign _ _ _ _ rfl false _ q251 (@Iff.mpr _ _ (@Tropic.Step.pow_odd _ q4 q9 1 rfl _) (Classical.byContradiction q118))
   have q254 := fun (q250 : Tropic.Good Mist.kit true true q10) => Tropic.Step.prod_nz Mist.kit q7 q9 q10 (@Eq.refl ℝ q10) q230 q237 (Tropic.Step.sign_zero _ _ q252 q250)
   have q256 := fun (q1 : (¬1 ≤ q2 * q3 ^ 2 * q4 ^ 3 :)) => have q249 := (fun (q247 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q10)) => have q248 := (@Iff.mpr (1 ≤ q2 * q3 ^ 2 * q4 ^ 3 :) (Tropic.Good Mist.kit true true
     (Tropic.Op.sub Mist.kit q12 q10)) (Tropic.Op.leSub Mist.kit q12 q10) q247 :); (q1 q248 :) :);
     (Tropic.Lin.finish Mist.kit q26 true q13 true (Tropic.Pack.spot (Nat.pow 1617 11)) (@Tropic.spot_intro _ _ 11 _ 1617 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1617 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1617 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 1617 2)) (Tropic.Pack.spot (Nat.pow 1617 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 4))
        (Tropic.Pack.spot (Nat.pow 1617 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 3)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1617 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 1617 7)) 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 5)) (Tropic.Pack.spot (Nat.pow 1617 6))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 1617 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 9)) (Tropic.Pack.spot (Nat.pow 1617 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 8))))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 11)) (Tropic.Pack.spot (Nat.pow 1617 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 1617 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1617 14)) 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 1617 15)) (Tropic.Pack.spot (Nat.pow 1617 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 13)) (Tropic.Pack.spot (Nat.pow 1617 16)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 18)) (Tropic.Pack.spot (Nat.pow 1617 19))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 1617 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 7)) (Tropic.Pack.spot (Nat.pow 1617 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 20)))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 21)) (Tropic.Pack.spot (Nat.pow 1617 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 20))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 23)) (Tropic.Pack.spot (Nat.pow 1617 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 12))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 1617 7)) (Tropic.Pack.spot (Nat.pow 1617 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 24)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 1617 25)) (Tropic.Pack.spot (Nat.pow 1617 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 24))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 27))
        (Tropic.Pack.spot (Nat.pow 1617 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 14)))) 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 9)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1617 18)) (Tropic.Pack.spot (Nat.pow 1617 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 1617 23))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1617 25)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1617 27))) 2))))) q246 0 (@Tropic.checked _ q26 _ 1617 rfl rfl)
        (Mist.Rule.bridge_s q12 q10 false q249 q254) :)
   exact Classical.byContradiction q256)

lemma y_lower (hne : P ≠ 0) (hp : E.rho w P * E.slack w ^ 32 < 1) :
    1 ≤ w.v ((y E).eval P) * E.rho w P ^ 3 * E.slack w ^ 8 := by
  have h : (x E).eval P ^ 3 = (y E).eval P ^ 2 - E.a * (x E).eval P - E.b := by
    rw [eval_x, eval_y, show _ = _ from E.on hne]; ring
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v w) (eval (y E) P)
   let q3 := Model.rho E.toModel w P
   let q4 := Geo.slack E w
   let q5 : ℝ := Tropic.Op.pow Mist.kit q4 32
   let q6 : ℝ := Tropic.Op.mul Mist.kit q3 q5
   let q7 := Real.log q6
   let q8 : ℝ := Tropic.Step.one Mist.kit
   let q9 : ℝ := Tropic.Op.sub Mist.kit (Real.log q8) q7
   let q10 : ℝ := Tropic.Op.pow Mist.kit q3 2
   let q11 := DFunLike.coe (World.v w) (eval (x E) P)
   let q12 : ℝ := Tropic.Op.mul Mist.kit q11 q10
   let q13 := Real.log q12
   let q14 : ℝ := Tropic.Op.pow Mist.kit q4 3
   let q15 : ℝ := Tropic.Op.mul Mist.kit q12 q14
   let q16 := DFunLike.coe (World.v w) (Int.cast E.a)
   let q17 := DFunLike.coe (World.v w) (eval (x E) P ^ 3)
   let q18 := eval (y E) P ^ 2 - Int.cast E.a * eval (x E) P
   let q19 := DFunLike.coe (World.v w) (q18 - Int.cast E.b)
   have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q21 := World.loss w 2
   let q22 : ℝ := Tropic.Op.pow Mist.kit q11 3
   let q23 := DFunLike.coe (World.v w) q18
   let q24 := DFunLike.coe (World.v w) (Int.cast E.b)
   let q25 : ℝ := Tropic.Op.sup Mist.kit q23 q24
   let q26 := Real.log q25
   let q27 : ℝ := Tropic.Op.mul Mist.kit q21 q25
   let q28 := DFunLike.coe (World.v w) (eval (y E) P ^ 2)
   let q29 := DFunLike.coe (World.v w) (Int.cast E.a * eval (x E) P)
   let q30 : ℝ := Tropic.Op.sup Mist.kit q28 q29
   let q31 := Real.log q30
   let q32 := Real.log q29
   let q33 : ℝ := Tropic.Op.mul Mist.kit q21 q30
   let q34 : ℝ := Tropic.Op.mul Mist.kit q16 q11
   let q35 : ℝ := Tropic.Op.pow Mist.kit q3 3
   let q36 : ℝ := Tropic.Op.mul Mist.kit q2 q35
   let q37 := Real.log q36
   let q38 : ℝ := Tropic.Op.pow Mist.kit q4 8
   let q39 : ℝ := Tropic.Op.mul Mist.kit q36 q38
   let q40 := Real.log q39
   let q41 : ℝ := Tropic.Op.sub Mist.kit (Real.log q8) q40
   let q42 : (Tropic.Basis Mist.kit) := { base := 1289, env := Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) (Tropic.fork Mist.kit 1 (fun h =>
                                            Real.log q4) fun h => Real.log q3)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                            (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7) (Tropic.fork Mist.kit 5 (fun h => q7) fun h => q9))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q8)
                                            (Tropic.fork Mist.kit 8 (fun h => Real.log q10) fun h => Real.log q11)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q10)) fun h =>
                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q10)) q13) (Tropic.fork Mist.kit 12 (fun h => q13) fun h => Real.log q14)))) (Tropic.fork Mist.kit 20
                                            (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.add Mist.kit q13 (Real.log q14)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q13
                                            (Real.log q14)) (Real.log q15)) fun h => Real.log q15)) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q15)) fun h =>
                                            Tropic.Op.sub Mist.kit (Real.log q16) (Real.log q4)) (Tropic.fork Mist.kit 19 (fun h => Real.log q16) fun h => Real.log q17))) (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 22
                                            (Tropic.fork Mist.kit 21 (fun h => Real.log q19) fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q4)) (Tropic.fork Mist.kit 23 (fun h => Real.log q21) fun h => Real.log q22))
                                            (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit q26 (Real.log q23)) fun h => Real.log q23) (Tropic.fork Mist.kit 27 (fun h => q26) fun h =>
                                            Tropic.Op.add Mist.kit (Real.log q21) q26))))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 29 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q21) q26) (Real.log q27)) (Tropic.fork Mist.kit 30 (fun h => Real.log q27) fun h => Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q27))) (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h =>
     Tropic.Op.sub Mist.kit q31 q32) fun h => q32) (Tropic.fork Mist.kit 34 (fun h => q31) fun h => Tropic.Op.add Mist.kit (Real.log q21) q31))) (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 37 (Tropic.fork Mist.kit 36 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) q31) (Real.log q33)) fun h => Real.log q33) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log q23) (Real.log q33)) fun h => Tropic.Op.add Mist.kit
     (Real.log q16) (Real.log q11))) (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16) (Real.log q11)) (Real.log q34)) fun h => Real.log q34) (Tropic.fork Mist.kit 42
     (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit q26 (Real.log q24))))) (Tropic.fork Mist.kit 50 (Tropic.fork Mist.kit 46 (Tropic.fork Mist.kit 44 (fun h => Real.log q24)
     (Tropic.fork Mist.kit 45 (fun h => Tropic.Op.sub Mist.kit (Real.log q24) (Real.log q4)) fun h => Real.log q35)) (Tropic.fork Mist.kit 48 (Tropic.fork Mist.kit 47 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2)
     (Real.log q35)) (Tropic.fork Mist.kit 49 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q35)) q37) fun h => q37))) (Tropic.fork Mist.kit 54 (Tropic.fork Mist.kit 52 (Tropic.fork Mist.kit 51 (fun h =>
     Real.log q38) fun h => Tropic.Op.add Mist.kit q37 (Real.log q38)) (Tropic.fork Mist.kit 53 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q37 (Real.log q38)) q40) fun h => q40)) (Tropic.fork Mist.kit 56
     (Tropic.fork Mist.kit 55 (fun h => q41) fun h => Tropic.Op.sub Mist.kit q31 (Real.log q28)) (Tropic.fork Mist.kit 57 (fun h => Real.log q28) fun h => Real.log (Tropic.Op.pow Mist.kit q2 2)))))) }
   have q43 := Tropic.spot_intro Mist.kit q42 2 (Real.log q3) 1289 rfl rfl
   have q44 := Tropic.spot_intro Mist.kit q42 0 (Real.log q5) 1289 rfl rfl
   have q45 := Tropic.spot_intro Mist.kit q42 3 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) 1289 rfl rfl
   have q46 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5))
   have q47 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q43 _ _ q44 _ _ q45 q46)
   have q48 := Tropic.spot_intro Mist.kit q42 4 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7) 1289 rfl rfl
   have q49 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7
   have q50 := Tropic.Lin.radd _ _ _ _ q48 _ _ (Tropic.spot_intro Mist.kit q42 5 q7 1289 rfl rfl) _ _ q45 q49
   have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q47 4) _ (Tropic.Lin.rzTimes _ _ _ q50 4)
   have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 1289 rfl rfl) 1 32 (@Mist.Rule.log_pow q4 32)) 4) _ q51
   have q53 := Tropic.spot_intro Mist.kit q42 7 (Real.log q8) 1289 rfl rfl
   have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q42 6 q9 1289 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q42 5 q7 1289 rfl rfl) _ _ q53 (Tropic.Op.subRow Mist.kit (Real.log q8) q7)
   have q55 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q54) 4
   have q56 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q42 _ (@Tropic.Lin.rscale _ q42 _ _ (@Tropic.spot_intro _ q42 8 _ 1289 rfl rfl) _ _ q43 1 2 (@Mist.Rule.log_pow q3 2))) 2
   have q57 := Tropic.Lin.rzPlus _ _ _ q56 _ (@Tropic.Lin.rzTimes _ q42 _ (@Tropic.Lin.radd _ q42 _ _ (@Tropic.spot_intro _ q42 9 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 8 _ 1289 rfl rfl) _ _
     (@Tropic.spot_intro _ q42 10 _ 1289 rfl rfl) rfl) 2)
   have q58 := Tropic.Lin.rzPlus _ _ _ q52 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q57)
   have q59 := Tropic.spot_intro Mist.kit q42 12 q13 1289 rfl rfl
   have q60 := Tropic.spot_intro Mist.kit q42 11 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q10)) q13) 1289 rfl rfl
   have q61 := Tropic.spot_intro Mist.kit q42 10 (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q10)) 1289 rfl rfl
   have q62 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q10)) q13
   have q63 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q60 _ _ q59 _ _ q61 q62)
   have q64 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q42 _ (@Tropic.Lin.rscale _ q42 _ _ (@Tropic.spot_intro _ q42 13 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 1 _ 1289 rfl rfl) 1 3 (@Mist.Rule.log_pow q4 3))) 2
   have q65 := Tropic.Lin.rzPlus _ _ _ q64 _ (@Tropic.Lin.rzTimes _ q42 _ (@Tropic.Lin.radd _ q42 q13 _ q59 _ _ (@Tropic.spot_intro _ q42 13 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 14 _ 1289 rfl rfl) rfl) 2)
   have q66 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q63 2) _ q65
   have q67 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q42 _ (@Tropic.Lin.radd _ q42 _ _ (@Tropic.spot_intro _ q42 15 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 16 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 14 _ 1289 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) 2
   have q68 := Tropic.spot_intro Mist.kit q42 17 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q15)) 1289 rfl rfl
   have q69 := Tropic.spot_intro Mist.kit q42 16 (Real.log q15) 1289 rfl rfl
   have q70 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q15)
   have q71 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q68 _ _ q69 _ _ q53 q70) 2
   have q72 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q42 _ _ (@Tropic.spot_intro _ q42 20 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 21 _ 1289 rfl rfl) (@Mist.Rule.eq_log q17 q19 (@congrArg _ ℝ _ _ _ h)))
   have q73 := Tropic.spot_intro Mist.kit q42 1 (Real.log q4) 1289 rfl rfl
   have q74 := Tropic.spot_intro Mist.kit q42 18 (Tropic.Op.sub Mist.kit (Real.log q16) (Real.log q4)) 1289 rfl rfl
   have q75 := Tropic.spot_intro Mist.kit q42 19 (Real.log q16) 1289 rfl rfl
   have q76 := Tropic.Op.subRow Mist.kit (Real.log q16) (Real.log q4)
   have q77 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q74 _ _ q73 _ _ q75 q76) 120
   have q78 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q67 _ q71) _ (Tropic.Lin.rzPlus _ _ _ q77 _ q72)
   have q79 := Tropic.Lin.rzPlus _ _ _ q58 _ (Tropic.Lin.rzPlus _ _ _ q66 _ q78)
   have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ q42 _ _ (@Tropic.spot_intro _ q42 24 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 9 _ 1289 rfl rfl) 1 3 (@Mist.Rule.log_pow q11 3)) _ (@Tropic.Lin.req _ q42 _ _
     (@Tropic.spot_intro _ q42 20 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 24 _ 1289 rfl rfl) (@Mist.Rule.eq_log q17 q22 (@Mist.Abs.pow _ _ _ _ _)))
   have q81 := Tropic.spot_intro Mist.kit q42 23 (Real.log q21) 1289 rfl rfl
   have q82 := Tropic.Op.subRow Mist.kit (Real.log q21) (Real.log q4)
   have q83 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q42 22 _ 1289 rfl rfl) _ _ q73 _ _ q81 q82
   have q84 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q83 2) _ q80
   have q85 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q42 _ _ (@Tropic.spot_intro _ q42 29 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 30 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 28 _ 1289 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q86 := Tropic.spot_intro Mist.kit q42 31 (Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q27)) 1289 rfl rfl
   have q87 := Tropic.spot_intro Mist.kit q42 30 (Real.log q27) 1289 rfl rfl
   have q88 := Tropic.spot_intro Mist.kit q42 21 (Real.log q19) 1289 rfl rfl
   have q89 := Tropic.Op.subRow Mist.kit (Real.log q19) (Real.log q27)
   have q90 := Tropic.Lin.rzPlus _ _ _ q85 _ (Tropic.Lin.radd _ _ _ _ q86 _ _ q87 _ _ q88 q89)
   have q91 := Tropic.spot_intro Mist.kit q42 27 q26 1289 rfl rfl
   have q92 := Tropic.spot_intro Mist.kit q42 25 (Tropic.Op.sub Mist.kit q26 (Real.log q23)) 1289 rfl rfl
   have q93 := Tropic.spot_intro Mist.kit q42 26 (Real.log q23) 1289 rfl rfl
   have q94 := Tropic.Lin.radd _ _ _ _ q92 _ _ q93 _ _ q91 (Tropic.Op.subRow Mist.kit q26 (Real.log q23))
   have q95 := Tropic.Lin.radd _ _ _ _ q81 _ _ q91 _ _ (@Tropic.spot_intro _ q42 28 _ 1289 rfl rfl) rfl
   have q96 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q94 _ q95) _ q90
   have q97 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q42 _ _ q81 q31 _ (@Tropic.spot_intro _ q42 34 q31 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 35 _ 1289 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q42 _ (@Tropic.Lin.radd _ q42 _ _
     (@Tropic.spot_intro _ q42 36 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 37 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 35 _ 1289 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q98 := Tropic.spot_intro Mist.kit q42 33 q32 1289 rfl rfl
   have q99 := Tropic.spot_intro Mist.kit q42 34 q31 1289 rfl rfl
   have q100 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q42 32 _ 1289 rfl rfl) _ _ q98 _ _ q99 (Tropic.Op.subRow Mist.kit q31 q32)
   have q101 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q42 q32 _ q98 _ _ (@Tropic.spot_intro _ q42 41 _ 1289 rfl rfl) (@Mist.Rule.eq_log q29 q34 (@Mist.Abs.mul _ _ _ _ _)))
   have q102 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q42 _ (@Tropic.Lin.radd _ q42 _ _ (@Tropic.spot_intro _ q42 40 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 41 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 39 _ 1289 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q101
   have q103 := Tropic.spot_intro Mist.kit q42 38 (Tropic.Op.sub Mist.kit (Real.log q23) (Real.log q33)) 1289 rfl rfl
   have q104 := Tropic.spot_intro Mist.kit q42 37 (Real.log q33) 1289 rfl rfl
   have q105 := Tropic.Op.subRow Mist.kit (Real.log q23) (Real.log q33)
   have q106 := Tropic.Lin.radd _ _ _ _ q103 _ _ q104 _ _ q93 q105
   have q107 := Tropic.spot_intro Mist.kit q42 9 (Real.log q11) 1289 rfl rfl
   have q108 := Tropic.Lin.radd _ _ _ _ q75 _ _ q107 _ _ (@Tropic.spot_intro _ q42 39 _ 1289 rfl rfl) rfl
   have q109 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q106 _ q108) _ q102
   have q110 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q100 _ q97) _ q109
   have q111 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q84 _ q96) _ q110
   have q112 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q79 _ q111)
   have q113 := Tropic.Step.of_zero Mist.kit (Real.log q8) true Real.log_one
   have q114 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q53 q113) 2
   have q119 := fun (q116 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q6)) => have q117 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q6)) (Tropic.Op.leSub Mist.kit q8 q6) q116 :);
     (@Iff.mp (q3 * q4 ^ 32 < 1 :) _ (Tropic.Op.ltNot Mist.kit q6 q8) hp q117 :)
   have q120 := Tropic.Step.prod_sign Mist.kit q3 q5 q6 rfl false false (@And.left _ _ (@Model.rho_basic _ w P)) (Tropic.Step.pow_even Mist.kit q4 q5 16 rfl)
   have q121 := @Mist.Abs.pow ℂ Complex.instField (World.v w) (eval (x E) P) 3
   have q122 := Mist.Rule.eq_sign _ _ false (@congrArg _ ℝ _ _ (DFunLike.coe (World.v w)) h)
   have q123 := @Iff.mpr (Tropic.Good Mist.kit true false q17) (Tropic.Good Mist.kit true false q19) q122 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q124 := @Iff.mp (Tropic.Good Mist.kit true false q17) (Tropic.Good Mist.kit true false q22) (Mist.Rule.eq_sign _ _ false q121) q123
   have q125 := Iff.mp (Tropic.Step.pow_odd Mist.kit q11 q22 1 rfl false) q124
   have q130 := @Iff.mp (q3 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q8)) (Tropic.Op.leSub Mist.kit q3 q8) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
   have q132 := fun (q129 : ¬Tropic.Good Mist.kit true false q8) => Mist.Rule.bridge_np q3 q8 true q130 q129 (@And.left _ _ (@Model.rho_basic _ w P))
   have q133 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q4)) (Tropic.Op.leSub Mist.kit q8 q4) (And.left (Geo.slack_basic E w))
   have q135 := fun (q128 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q8 q4 true q133 q128 (Classical.byContradiction q132)
   have q136 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q4 q14 1 rfl false) (Classical.byContradiction q135)
   have q138 := @Iff.mp (1 ≤ q11 * q3 ^ 2 * q4 ^ 3 :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q15)) (Tropic.Op.leSub Mist.kit q8 q15) (x_lower hne hp)
   have q140 := fun (q115 : Tropic.Good Mist.kit false false q3) => have q126 := (@Iff.mpr (Tropic.Good Mist.kit false false q10) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q10 1 rfl) q115 :);
     have q127 := (Tropic.Step.prod_sign _ _ _ q12 rfl _ _ q125 (Tropic.Step.of_zero Mist.kit q10 true q126) :); have q137 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q127 q136 :);
     (Mist.Rule.bridge_pn q8 q6 false q119 q120 (Mist.Rule.bridge_nn q8 q15 true q138 q137) :)
   have q142 := Tropic.Step.prod_sign Mist.kit q11 q10 q12 (@Eq.refl ℝ q12) false false q125 (Tropic.Step.pow_even Mist.kit q3 q10 1 rfl)
   have q147 := fun (q141 : Tropic.Good Mist.kit false false q5) => have q143 := (@Iff.mp (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q5 31 rfl) q141 :);
     have q144 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q4 q14 1 rfl true) (Tropic.Step.of_zero Mist.kit q4 true q143) :); have q145 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q142 q144 :);
     (Mist.Rule.bridge_pn q8 q6 false q119 q120 (Mist.Rule.bridge_nn q8 q15 true q138 q145) :)
   have q148 := Tropic.Step.prod_nz Mist.kit q3 q5 q6 rfl q140 q147
   have q149 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7) true (Mist.Rule.log_mul _ _ _ rfl q148)
   have q150 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 4))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q48 q149) 4
   have q157 := fun (q151 : Tropic.Good Mist.kit false false q11) => have q152 := (@Iff.mpr (Tropic.Good Mist.kit false false q22) (Tropic.Good Mist.kit false false q11) (Tropic.Step.pow_zero_link Mist.kit q11 q22 2 rfl) q151 :);
     have q153 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q11 q22 1 rfl true) (Tropic.Step.of_zero Mist.kit q22 true q152) :); have q154 := (Tropic.Step.prod_sign Mist.kit q11 q10 q12 (@Eq.refl ℝ q12) true false q153
     (Tropic.Step.pow_even Mist.kit q3 q10 1 rfl) :); have q155 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q154 q136 :); (Mist.Rule.bridge_pn q8 q6 false q119 q120 (Mist.Rule.bridge_nn q8 q15 true q138 q155) :)
   have q162 := fun (q158 : Tropic.Good Mist.kit false false q10) => have q159 := (Tropic.Step.prod_sign _ _ _ q12 rfl _ _ q125 (Tropic.Step.of_zero Mist.kit q10 true q158) :);
     have q160 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q159 q136 :); (Mist.Rule.bridge_pn q8 q6 false q119 q120 (Mist.Rule.bridge_nn q8 q15 true q138 q160) :)
   have q163 := Tropic.Step.prod_nz Mist.kit q11 q10 q12 rfl q157 q162
   have q164 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q10)) q13) false (Mist.Rule.log_mul _ _ _ rfl q163)
   have q165 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1289 11)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q60 q164) 2
   have q166 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q112 _ q114) _ (Tropic.Lin.plus _ _ _ _ _ q150 _ q165)
   have q172 := fun (q167 : Tropic.Good Mist.kit false false q14) => have q168 := (@Iff.mp (Tropic.Good Mist.kit false false q14) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q14 2 rfl) q167 :);
     have q169 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q4 q14 1 rfl true) (Tropic.Step.of_zero Mist.kit q4 true q168) :); have q170 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q142 q169 :);
     (Mist.Rule.bridge_pn q8 q6 false q119 q120 (Mist.Rule.bridge_nn q8 q15 true q138 q170) :)
   have q173 := Tropic.Step.prod_nz Mist.kit q12 q14 q15 (@Eq.refl ℝ q15) q163 q172
   have q174 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q13 (Real.log q14)) (Real.log q15)) false (Mist.Rule.log_mul _ _ _ rfl q173)
   have q175 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro _ q42 15 _ 1289 rfl rfl) q174
   have q176 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1289 15)) q175 2
   have q177 := Mist.Rule.bridge_lr q8 q15 false q138 (Mist.Rule.bridge_pn q8 q6 false q119 q120)
   have q178 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 17))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q68 q177) 2
   have q180 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q4)
   have q181 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q42 42 _ 1289 rfl rfl) _ _ q73 _ _ q53 q180
   have q182 := Tropic.Lin.rzPlus _ _ _ q72 _ (Tropic.Lin.rzTimes _ _ _ q181 120)
   have q183 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q67 _ q71) _ q182
   have q184 := Tropic.Lin.rzPlus _ _ _ q58 _ (Tropic.Lin.rzPlus _ _ _ q66 _ q183)
   have q185 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q184 _ q111)
   have q186 := Tropic.Step.of_zero Mist.kit (Real.log q8) false Real.log_one
   have q187 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1289 7)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q53 q186) 118
   have q188 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q185 _ q187) _ (Tropic.Lin.plus _ _ _ _ _ q150 _ q165)
   have q189 := Mist.Rule.bridge_lr q8 q4 false q133 (Mist.Rule.bridge_pn q8 q6 false q119 q120)
   have q190 := Tropic.Lin.ofGood _ _ true q9 true _ _ (@Tropic.spot_intro _ q42 42 _ 1289 rfl rfl) q189
   have q191 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 42))) q190 120
   have q196 := Mist.Rule.eq_sign _ _ true (@congrArg _ ℝ _ _ (DFunLike.coe (World.v w)) h)
   have q197 := Mist.Rule.bridge_nn q25 q23 false (Tropic.Op.maxX Mist.kit q23 q24) (@And.left _ _ (@Mist.Abs.basic _ _ _ q18))
   have q199 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q19 q27)) (Tropic.Op.leSub Mist.kit q19 q27) (World.v_sub w q18 (Int.cast E.b))
   have q206 := fun (q195 : Tropic.Good Mist.kit true true q21) => have q198 := (Tropic.Step.prod_sign Mist.kit q21 q25 q27 (@Eq.refl ℝ q27) true false q195 q197 :); have q200 := (@Iff.mpr (Tropic.Good Mist.kit true true q17)
     (Tropic.Good Mist.kit true true q19) q196 (Mist.Rule.bridge_nn q19 q27 true q199 q198) :); have q201 := (@Iff.mp (Tropic.Good Mist.kit true true q17) (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true q121) q200 :);
     have q202 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q11 q22 1 rfl true) q201 :); have q203 := (Tropic.Step.prod_sign Mist.kit q11 q10 q12 (@Eq.refl ℝ q12) true false q202 (Tropic.Step.pow_even Mist.kit q3 q10 1 rfl) :);
     have q204 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q203 q136 :); (Mist.Rule.bridge_pn q8 q6 false q119 q120 (Mist.Rule.bridge_nn q8 q15 true q138 q204) :)
   have q207 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q21 q4)) (Tropic.Op.leSub Mist.kit q21 q4) (And.right (Geo.slack_basic E w))
   have q208 := Tropic.Lin.ofGood _ _ true q9 true _ _ (@Tropic.spot_intro _ q42 22 _ 1289 rfl rfl) (Mist.Rule.bridge_lr q21 q4 false q207 q206)
   have q209 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 22))) q208 2
   have q211 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q42 _ (@Tropic.Lin.rscale _ q42 _ _ q44 _ _ q73 1 32 (@Mist.Rule.log_pow q4 32)) 6) _ (@Tropic.Lin.rzTimes _ q42 _ q47 6)
   have q212 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q42 _ (@Tropic.Lin.rscale _ q42 _ _ (@Tropic.spot_intro _ q42 8 _ 1289 rfl rfl) _ _ q43 1 2 (@Mist.Rule.log_pow q3 2))) 3
   have q213 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q42 _ (Tropic.Lin.rzNeg _ _ _ q54) 6) _ q212
   have q214 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q42 _ q50 6) _ q213
   have q215 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q42 _ (@Tropic.Lin.radd _ q42 _ _ q107 _ _ (@Tropic.spot_intro _ q42 8 _ 1289 rfl rfl) _ _ q61 rfl) 3) _ (@Tropic.Lin.rzTimes _ q42 _ q63 3)
   have q216 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q42 _ (@Tropic.Lin.rscale _ q42 _ _ (@Tropic.spot_intro _ q42 13 _ 1289 rfl rfl) _ _ q73 1 3 (@Mist.Rule.log_pow q4 3))) 3
   have q217 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q42 _ (@Tropic.Lin.radd _ q42 _ _ (@Tropic.spot_intro _ q42 15 _ 1289 rfl rfl) _ _ q69 _ _ (@Tropic.spot_intro _ q42 14 _ 1289 rfl rfl) (@Tropic.Op.subRow _ _ _))) 3
   have q218 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q42 _ (@Tropic.Lin.radd _ q42 q13 _ q59 _ _ (@Tropic.spot_intro _ q42 13 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 14 _ 1289 rfl rfl) rfl) 3) _ q217
   have q219 := Tropic.Lin.rzPlus _ _ _ q215 _ (Tropic.Lin.rzPlus _ _ _ q216 _ q218)
   have q220 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q211 _ q214) _ q219
   have q221 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q68 _ _ q69 _ _ q53 q70) 3
   have q222 := Tropic.spot_intro Mist.kit q42 45 (Tropic.Op.sub Mist.kit (Real.log q24) (Real.log q4)) 1289 rfl rfl
   have q223 := Tropic.spot_intro Mist.kit q42 44 (Real.log q24) 1289 rfl rfl
   have q224 := Tropic.Op.subRow Mist.kit (Real.log q24) (Real.log q4)
   have q225 := Tropic.Lin.radd _ _ _ _ q222 _ _ q73 _ _ q223 q224
   have q226 := Tropic.Lin.rzPlus _ _ _ q221 _ (Tropic.Lin.rzTimes _ _ _ q225 182)
   have q227 := Tropic.Lin.rzPlus _ _ _ q72 _ (@Tropic.Lin.rzPlus _ q42 _ q83 _ (@Tropic.Lin.rscale _ q42 _ _ (@Tropic.spot_intro _ q42 24 _ 1289 rfl rfl) _ _ q107 1 3 (@Mist.Rule.log_pow q11 3)))
   have q228 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q42 20 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 24 _ 1289 rfl rfl) (Mist.Rule.eq_log _ _ q121)
   have q229 := Tropic.spot_intro Mist.kit q42 43 (Tropic.Op.sub Mist.kit q26 (Real.log q24)) 1289 rfl rfl
   have q230 := Tropic.Lin.radd _ _ _ _ q229 _ _ q223 _ _ q91 (Tropic.Op.subRow Mist.kit q26 (Real.log q24))
   have q231 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q228 _ q230) _ (Tropic.Lin.rzPlus _ _ _ q95 _ q90)
   have q232 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q226 _ q227) _ q231
   have q233 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q220 _ q232)
   have q234 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q53 q113) 3
   have q235 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 4))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q48 q149) 6
   have q236 := Tropic.Lin.plus _ _ _ _ _ q233 _ (Tropic.Lin.plus _ _ _ _ _ q234 _ q235)
   have q237 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1289 11)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q60 q164) 3
   have q238 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1289 15)) q175 3
   have q239 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 17))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q68 q177) 3
   have q240 := Tropic.Lin.plus _ _ _ _ _ q237 _ (Tropic.Lin.plus _ _ _ _ _ q238 _ q239)
   have q242 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q42 _ q181 182) _ (@Tropic.Lin.rzPlus _ q42 _ q83 _ (@Tropic.Lin.rscale _ q42 _ _ (@Tropic.spot_intro _ q42 24 _ 1289 rfl rfl) _ _ q107 1 3 (@Mist.Rule.log_pow q11 3)))
   have q243 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q42 _ q221 _ q72) _ q242
   have q244 := Tropic.Lin.rzPlus _ _ _ q220 _ (Tropic.Lin.rzPlus _ _ _ q243 _ q231)
   have q245 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1289 7)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q53 q186) 179
   have q246 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q244) _ (Tropic.Lin.plus _ _ _ _ _ q245 _ q235)
   have q256 := fun (q248 : ¬Tropic.Good Mist.kit true false q21) => have q249 := (Tropic.Step.prod_sign Mist.kit q21 q25 q27 rfl true false (Tropic.Step.sign_cover _ _ q248) q197 :); have q250 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q17) (Tropic.Good Mist.kit true true q19) q196 (Mist.Rule.bridge_nn q19 q27 true q199 q249) :); have q251 := (@Iff.mp (Tropic.Good Mist.kit true true q17) (Tropic.Good Mist.kit true true q22)
     (Mist.Rule.eq_sign _ _ true q121) q250 :); have q252 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q11 q22 1 rfl true) q251 :); have q253 := (Tropic.Step.prod_sign Mist.kit q11 q10 q12 (@Eq.refl ℝ q12) true false q252
     (Tropic.Step.pow_even Mist.kit q3 q10 1 rfl) :); have q254 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q253 q136 :); (Mist.Rule.bridge_pn q8 q6 false q119 q120 (Mist.Rule.bridge_nn q8 q15 true q138 q254) :)
   have q264 := fun (q247 : Tropic.Good Mist.kit true true q25) => have q257 := (Tropic.Step.prod_sign _ _ _ q27 rfl _ _ (Classical.byContradiction q256) q247 :); have q258 := (@Iff.mpr (Tropic.Good Mist.kit true true q17)
     (Tropic.Good Mist.kit true true q19) q196 (Mist.Rule.bridge_nn q19 q27 true q199 q257) :); have q259 := (@Iff.mp (Tropic.Good Mist.kit true true q17) (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true q121) q258 :);
     have q260 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q11 q22 1 rfl true) q259 :); have q261 := (Tropic.Step.prod_sign Mist.kit q11 q10 q12 (@Eq.refl ℝ q12) true false q260 (Tropic.Step.pow_even Mist.kit q3 q10 1 rfl) :);
     have q262 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q261 q136 :); (Mist.Rule.bridge_pn q8 q6 false q119 q120 (Mist.Rule.bridge_nn q8 q15 true q138 q262) :)
   have q275 := fun (q267 : Tropic.Good Mist.kit false false q21) => have q268 := (Tropic.Step.prod_sign Mist.kit q21 q25 q27 (@Eq.refl ℝ q27) true false (Tropic.Step.of_zero Mist.kit q21 true q267) q197 :); have q269 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q17) (Tropic.Good Mist.kit true true q19) q196 (Mist.Rule.bridge_nn q19 q27 true q199 q268) :); have q270 := (@Iff.mp (Tropic.Good Mist.kit true true q17) (Tropic.Good Mist.kit true true q22)
     (Mist.Rule.eq_sign _ _ true q121) q269 :); have q271 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q11 q22 1 rfl true) q270 :); have q272 := (Tropic.Step.prod_sign Mist.kit q11 q10 q12 (@Eq.refl ℝ q12) true false q271
     (Tropic.Step.pow_even Mist.kit q3 q10 1 rfl) :); have q273 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q272 q136 :); (Mist.Rule.bridge_pn q8 q6 false q119 q120 (Mist.Rule.bridge_nn q8 q15 true q138 q273) :)
   have q284 := fun (q276 : Tropic.Good Mist.kit false false q25) => have q277 := (Tropic.Step.prod_sign _ _ _ q27 rfl _ _ (Classical.byContradiction q256) (Tropic.Step.of_zero Mist.kit q25 true q276) :); have q278 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q17) (Tropic.Good Mist.kit true true q19) q196 (Mist.Rule.bridge_nn q19 q27 true q199 q277) :); have q279 := (@Iff.mp (Tropic.Good Mist.kit true true q17) (Tropic.Good Mist.kit true true q22)
     (Mist.Rule.eq_sign _ _ true q121) q278 :); have q280 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q11 q22 1 rfl true) q279 :); have q281 := (Tropic.Step.prod_sign Mist.kit q11 q10 q12 (@Eq.refl ℝ q12) true false q280
     (Tropic.Step.pow_even Mist.kit q3 q10 1 rfl) :); have q282 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q281 q136 :); (Mist.Rule.bridge_pn q8 q6 false q119 q120 (Mist.Rule.bridge_nn q8 q15 true q138 q282) :)
   have q285 := Tropic.Step.prod_nz Mist.kit q21 q25 q27 rfl q275 q284
   have q286 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) q26) (Real.log q27)) false (Mist.Rule.log_mul _ _ _ rfl q285)
   have q287 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro _ q42 29 _ 1289 rfl rfl) q286
   have q293 := fun (q288 : Tropic.Good Mist.kit true true q19) => have q289 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q11 q22 1 rfl true) (@Iff.mp _ _ (Mist.Rule.eq_sign _ _ true q121) (@Iff.mpr _ _ q196 q288)) :);
     have q290 := (Tropic.Step.prod_sign Mist.kit q11 q10 q12 (@Eq.refl ℝ q12) true false q289 (Tropic.Step.pow_even Mist.kit q3 q10 1 rfl) :); have q291 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q290 q136 :);
     (Mist.Rule.bridge_pn q8 q6 false q119 q120 (Mist.Rule.bridge_nn q8 q15 true q138 q291) :)
   have q294 := Tropic.Lin.ofGood _ _ true q9 true _ _ q86 (Mist.Rule.bridge_lr q19 q27 false q199 q293)
   have q295 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1289 29)) q287 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 31))) q294
   have q297 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 42))) q190 182
   have q298 := Tropic.Lin.plus _ _ _ _ _ q297 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 22))) q208
   have q304 := fun (q302 : Tropic.Good Mist.kit true true q6) => Tropic.Step.prod_nz Mist.kit q3 q5 q6 rfl q140 q147 (Tropic.Step.sign_zero _ _ q120 q302)
   have q316 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q24 q4)) (Tropic.Op.leSub Mist.kit q24 q4) (@And.right _ _ (@Geo.v_coeff E w))
   have q323 := fun (q210 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q25 q23)) => have q265 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q23 q24 q210) :);
     have q266 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q229 (Mist.Rule.bridge_lr q25 q24 false q265 q264) :); have q296 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 43))) q266 _ q295 :); have q306 := (fun
     (q241 : ¬Tropic.Good Mist.kit true false (Real.log q24)) => have q299 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q223 (@Tropic.Step.sign_cover _ _ q241) :); have q300 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 44))) q299 _ q298 :); have q301 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q246 _ q240) _ (Tropic.Lin.plus _ _ _ _ _ q300 _ q296) :); (Tropic.Lin.finish Mist.kit q42 true q9 true (Tropic.Pack.spot
     (Nat.pow 1289 6)) (Tropic.spot_intro Mist.kit q42 6 q9 1289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 1)) 32))) 6) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1289 2)) (Tropic.Pack.spot (Nat.pow 1289 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 3))))) 6)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 4))
     (Tropic.Pack.spot (Nat.pow 1289 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 3)))) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 6))
     (Tropic.Pack.spot (Nat.pow 1289 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7))))) 6) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 8)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 2)) 2)))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 9)) (Tropic.Pack.spot (Nat.pow 1289 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 10)))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 11)) (Tropic.Pack.spot (Nat.pow 1289 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1289 10))))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 1289 1)) 3)))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 12)) (Tropic.Pack.spot (Nat.pow 1289 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 14)))) 3)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 15)) (Tropic.Pack.spot (Nat.pow 1289 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 14))))) 3))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 17)) (Tropic.Pack.spot (Nat.pow 1289 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7)))) 3)
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 21)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1289 42)) (Tropic.Pack.spot (Nat.pow 1289 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7)))) 182) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 22)) (Tropic.Pack.spot
     (Nat.pow 1289 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 23)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 9)) 3))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 43))
     (Tropic.Pack.spot (Nat.pow 1289 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 23)) (Tropic.Pack.spot (Nat.pow 1289 27)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 29)) (Tropic.Pack.spot (Nat.pow 1289 30))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1289 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 31)) (Tropic.Pack.spot (Nat.pow 1289 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 21))))))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 7)) 179) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 4))) 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 11)) 3) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 15)) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 17))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 44)))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 42))) 182) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 43)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 31))))))) q301 5 (@Tropic.checked _ q42 _ 1289 rfl rfl) (Mist.Rule.bridge_s q8 q6 false q119 q304) :) :);
     have q307 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q223 (Classical.byContradiction q306) :); have q308 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1289 44)) q307 181 :); have q315 := (fun
     (q309 : Tropic.Good Mist.kit true true q24) => have q310 := (Tropic.Step.sign_zero Mist.kit q24 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q309 :); have q311 := (Tropic.Step.of_zero Mist.kit (Real.log q24) true
     (Mist.Rule.log_z _ q310) :); have q312 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 44))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q223 q311) _ q298 :); have q313 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q246 _ q240) _ (Tropic.Lin.plus _ _ _ _ _ q312 _ q296) :); (Tropic.Lin.finish Mist.kit q42 true q9 true (Tropic.Pack.spot (Nat.pow 1289 6)) (Tropic.spot_intro Mist.kit q42 6 q9 1289 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 0)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 1)) 32))) 6) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 2)) (Tropic.Pack.spot (Nat.pow 1289 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1289 3))))) 6)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 4)) (Tropic.Pack.spot (Nat.pow 1289 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 3)))) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 6)) (Tropic.Pack.spot (Nat.pow 1289 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 7))))) 6) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 2)) 2)))) 3))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 9)) (Tropic.Pack.spot (Nat.pow 1289 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 10)))) 3)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 11)) (Tropic.Pack.spot (Nat.pow 1289 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 10))))) 3)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 1)) 3)))) 3) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 12)) (Tropic.Pack.spot (Nat.pow 1289 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 14)))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 15)) (Tropic.Pack.spot (Nat.pow 1289 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 14))))) 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 17)) (Tropic.Pack.spot (Nat.pow 1289 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7)))) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1289 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 21)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 42)) (Tropic.Pack.spot (Nat.pow 1289 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7)))) 182) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 22)) (Tropic.Pack.spot (Nat.pow 1289 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 23)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 9)) 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 1289 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 43)) (Tropic.Pack.spot (Nat.pow 1289 44))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1289 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 23)) (Tropic.Pack.spot (Nat.pow 1289 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 28))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 29)) (Tropic.Pack.spot (Nat.pow 1289 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 28))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 31)) (Tropic.Pack.spot (Nat.pow 1289 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 21))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 7)) 179)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 4))) 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 11)) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 15)) 3)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 17))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 44))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1289 42))) 182) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 43))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 29))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 31))))))) q313 5 (@Tropic.checked _ q42 _ 1289 rfl rfl) (Mist.Rule.bridge_s q8 q6 false q119 q304) :) :); have q317 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q222
     (Mist.Rule.bridge_lr q24 q4 false q316 q315) :); have q318 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 45))) q317 182 :); have q319 := (Tropic.Lin.plus _ _ _ _ _ q318 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1289 22))) q208 :); have q320 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q308 _ q319) _ q296 :); have q321 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q236 _ q240) _ q320 :);
     (Tropic.Lin.finish Mist.kit q42 true q9 true (Tropic.Pack.spot (Nat.pow 1289 6)) (Tropic.spot_intro Mist.kit q42 6 q9 1289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 1)) 32))) 6) (Tropic.Pack.times
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 2)) (Tropic.Pack.spot (Nat.pow 1289 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 3))))) 6)) (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 4)) (Tropic.Pack.spot (Nat.pow 1289 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 3)))) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 6)) (Tropic.Pack.spot (Nat.pow 1289 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7))))) 6) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 2)) 2)))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 9)) (Tropic.Pack.spot (Nat.pow 1289 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 10)))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 1289 11)) (Tropic.Pack.spot (Nat.pow 1289 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 10))))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 1289 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 1)) 3)))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 12))
        (Tropic.Pack.spot (Nat.pow 1289 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 14)))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 15)) (Tropic.Pack.spot
        (Nat.pow 1289 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 14))))) 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 17))
        (Tropic.Pack.spot (Nat.pow 1289 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 45)) (Tropic.Pack.spot (Nat.pow 1289 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 44)))) 182)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 21))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 22)) (Tropic.Pack.spot (Nat.pow 1289 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 23)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 1289 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 9)) 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 20)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 1289 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 43)) (Tropic.Pack.spot (Nat.pow 1289 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 27))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 23)) (Tropic.Pack.spot (Nat.pow 1289 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 1289 29)) (Tropic.Pack.spot (Nat.pow 1289 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 31)) (Tropic.Pack.spot
        (Nat.pow 1289 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 21))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 1289 4))) 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 11)) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 15)) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 1289 17))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 44)) 181) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 45))) 182)
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 43))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 29)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 1289 31))))))) q321 5 (@Tropic.checked _ q42 _ 1289 rfl rfl) (Mist.Rule.bridge_s q8 q6 false q119 q304) :)
   have q324 := Mist.Rule.bridge_eq _ _ (Classical.byContradiction q323)
   have q325 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q26 (Real.log q23)) true q324
   have q326 := Tropic.Lin.plus _ _ _ _ _ q209 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 25))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q92 q325)
   have q328 := Tropic.spot_intro Mist.kit q42 55 q41 1289 rfl rfl
   have q329 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q42 _ (@Tropic.Lin.radd _ q42 _ _ (@Tropic.spot_intro _ q42 47 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 46 _ 1289 rfl rfl) _ _
     (@Tropic.spot_intro _ q42 48 _ 1289 rfl rfl) rfl)) 2
   have q330 := Tropic.spot_intro Mist.kit q42 50 q37 1289 rfl rfl
   have q331 := Tropic.spot_intro Mist.kit q42 49 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q35)) q37) 1289 rfl rfl
   have q332 := Tropic.spot_intro Mist.kit q42 48 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q35)) 1289 rfl rfl
   have q333 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q35)) q37
   have q334 := Tropic.Lin.radd _ _ _ _ q331 _ _ q330 _ _ q332 q333
   have q335 := Tropic.Lin.rzPlus _ _ _ q329 _ (Tropic.Lin.rzTimes _ _ _ q334 2)
   have q336 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q42 _ (@Tropic.Lin.rscale _ q42 _ _ (@Tropic.spot_intro _ q42 46 _ 1289 rfl rfl) _ _ q43 1 3 (@Mist.Rule.log_pow q3 3)) 2) _ q335
   have q337 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q42 _ (@Tropic.Lin.radd _ q42 q37 _ q330 _ _ (@Tropic.spot_intro _ q42 51 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 52 _ 1289 rfl rfl) rfl)) 2
   have q338 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q42 _ (@Tropic.Lin.rscale _ q42 _ _ (@Tropic.spot_intro _ q42 51 _ 1289 rfl rfl) _ _ q73 1 8 (@Mist.Rule.log_pow q4 8)) 2) _ q337
   have q339 := Tropic.spot_intro Mist.kit q42 54 q40 1289 rfl rfl
   have q340 := Tropic.Lin.radd _ _ _ _ q328 _ _ q339 _ _ q53 (Tropic.Op.subRow Mist.kit (Real.log q8) q40)
   have q341 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q340) 2
   have q342 := Tropic.spot_intro Mist.kit q42 53 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q37 (Real.log q38)) q40) 1289 rfl rfl
   have q343 := Tropic.spot_intro Mist.kit q42 52 (Tropic.Op.add Mist.kit q37 (Real.log q38)) 1289 rfl rfl
   have q344 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q37 (Real.log q38)) q40
   have q345 := Tropic.Lin.radd _ _ _ _ q342 _ _ q339 _ _ q343 q344
   have q346 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q345 2) _ q341
   have q347 := Tropic.Lin.rzPlus _ _ _ q336 _ (Tropic.Lin.rzPlus _ _ _ q338 _ q346)
   have q348 := Tropic.Lin.rzPlus _ _ _ q216 _ (@Tropic.Lin.rzTimes _ q42 _ (@Tropic.Lin.radd _ q42 q13 _ q59 _ _ (@Tropic.spot_intro _ q42 13 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 14 _ 1289 rfl rfl) rfl) 3)
   have q349 := Tropic.Lin.rzPlus _ _ _ q348 _ (@Tropic.Lin.rzPlus _ q42 _ q217 _ q221)
   have q350 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q42 _ q212 _ q215) _ q349
   have q351 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q42 _ q72 _ (@Tropic.Lin.rzPlus _ q42 _ (@Tropic.Lin.rzTimes _ q42 _ q181 5) _ (Tropic.Lin.rzTimes _ _ _ q83 2))) _ (@Tropic.Lin.rzPlus _ q42 _ q80 _
     (Tropic.Lin.rzPlus _ _ _ q94 _ q95))
   have q352 := Tropic.spot_intro Mist.kit q42 56 (Tropic.Op.sub Mist.kit q31 (Real.log q28)) 1289 rfl rfl
   have q353 := Tropic.spot_intro Mist.kit q42 57 (Real.log q28) 1289 rfl rfl
   have q354 := Tropic.Lin.radd _ _ _ _ q352 _ _ q353 _ _ q99 (Tropic.Op.subRow Mist.kit q31 (Real.log q28))
   have q355 := Tropic.Lin.radd _ _ _ _ q81 _ _ q99 _ _ (@Tropic.spot_intro _ q42 35 _ 1289 rfl rfl) rfl
   have q356 := Tropic.Lin.rzPlus _ _ _ q90 _ (Tropic.Lin.rzPlus _ _ _ q354 _ q355)
   have q357 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q42 _ (@Tropic.Lin.radd _ q42 _ _ (@Tropic.spot_intro _ q42 36 _ 1289 rfl rfl) _ _ q104 _ _ (@Tropic.spot_intro _ q42 35 _ 1289 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q106
   have q358 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q42 _ _ q353 _ _ (@Tropic.spot_intro _ q42 58 _ 1289 rfl rfl) (@Mist.Rule.eq_log q28 _ (@Mist.Abs.pow _ _ _ _ _)))
   have q359 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q42 _ (@Tropic.Lin.rscale _ q42 _ _ (@Tropic.spot_intro _ q42 58 _ 1289 rfl rfl) _ _ (@Tropic.spot_intro _ q42 47 _ 1289 rfl rfl) 1 2 (@Mist.Rule.log_pow q2 2))) _ q358
   have q360 := Tropic.Lin.rzPlus _ _ _ q356 _ (Tropic.Lin.rzPlus _ _ _ q357 _ q359)
   have q361 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q347 _ q350) _ (Tropic.Lin.rzPlus _ _ _ q351 _ q360)
   have q363 := @Mist.Abs.pow ℂ Complex.instField (World.v w) (eval (y E) P) 2
   have q364 := Tropic.Step.pow_zero_link Mist.kit q2 (Tropic.Op.pow Mist.kit q2 2) 1 rfl
   have q369 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q23 q33)) (Tropic.Op.leSub Mist.kit q23 q33) (@World.v_sub w _ _)
   have q370 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q323)
   have q386 := fun (q380 : Tropic.Good Mist.kit false false q35) => have q381 := (@Iff.mp (Tropic.Good Mist.kit false false q35) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q35 2 rfl) q380 :);
     have q382 := (@Iff.mpr (Tropic.Good Mist.kit false false q10) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q10 1 rfl) q381 :); have q383 := (Tropic.Step.prod_sign _ _ _ q12 rfl _ _ q125
     (Tropic.Step.of_zero Mist.kit q10 true q382) :); have q384 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q383 q136 :); (Mist.Rule.bridge_pn q8 q6 false q119 q120 (Mist.Rule.bridge_nn q8 q15 true q138 q384) :)
   have q395 := fun (q390 : Tropic.Good Mist.kit false false q38) => have q391 := (@Iff.mp (Tropic.Good Mist.kit false false q38) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q38 7 rfl) q390 :);
     have q392 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q4 q14 1 rfl true) (Tropic.Step.of_zero Mist.kit q4 true q391) :); have q393 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q142 q392 :);
     (Mist.Rule.bridge_pn q8 q6 false q119 q120 (Mist.Rule.bridge_nn q8 q15 true q138 q393) :)
   have q400 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1289 7)) (Tropic.Lin.ofGood _ _ _ q41 _ _ _ q53 q186) 6
   have q401 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1289 11)) (@Tropic.Lin.ofGood _ q42 _ q41 _ _ _ q60 q164) 3
   have q402 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1289 15)) (@Tropic.Lin.ofGood _ q42 _ q41 _ _ _ (@Tropic.spot_intro _ q42 15 _ 1289 rfl rfl) q174) 3
   have q403 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 17))) (Tropic.Lin.ofGood _ _ true q41 true _ _ q68 q177) 3
   have q404 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q400 _ q401) _ (Tropic.Lin.plus _ _ _ _ _ q402 _ q403)
   have q405 := Tropic.Lin.ofGood _ _ true q41 true _ _ (@Tropic.spot_intro _ q42 42 _ 1289 rfl rfl) q189
   have q406 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 42))) q405 5
   have q407 := Tropic.Lin.ofGood _ _ true q41 true _ _ (@Tropic.spot_intro _ q42 22 _ 1289 rfl rfl) (Mist.Rule.bridge_lr q21 q4 false q207 q206)
   have q408 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 22))) q407 2
   have q409 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 25))) (@Tropic.Lin.ofGood _ q42 _ q41 _ _ _ q92 q325) (Tropic.Pack.spot (Nat.pow 1289 29)) (@Tropic.Lin.ofGood _ q42 _ q41 _ _ _
     (@Tropic.spot_intro _ q42 29 _ 1289 rfl rfl) q286)
   have q410 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q406 _ q408) _ q409
   have q411 := Tropic.Lin.ofGood _ _ true q41 true _ _ q86 (Mist.Rule.bridge_lr q19 q27 false q199 q293)
   have q424 := fun (q414 : Tropic.Good Mist.kit false false q30) => have q415 := (Tropic.Step.prod_sign _ _ _ q33 rfl _ _ (Classical.byContradiction q256) (Tropic.Step.of_zero Mist.kit q30 true q414) :);
     have q416 := (Mist.Rule.bridge_nn q25 q23 true q370 (Mist.Rule.bridge_nn q23 q33 true q369 q415) :); have q417 := (Tropic.Step.prod_sign Mist.kit q21 q25 q27 (@Eq.refl ℝ q27) false true (Classical.byContradiction q256) q416 :);
     have q418 := (@Iff.mpr (Tropic.Good Mist.kit true true q17) (Tropic.Good Mist.kit true true q19) q196 (Mist.Rule.bridge_nn q19 q27 true q199 q417) :); have q419 := (@Iff.mp (Tropic.Good Mist.kit true true q17)
     (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true q121) q418 :); have q420 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q11 q22 1 rfl true) q419 :); have q421 := (Tropic.Step.prod_sign Mist.kit q11 q10 q12
     (@Eq.refl ℝ q12) true false q420 (Tropic.Step.pow_even Mist.kit q3 q10 1 rfl) :); have q422 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q421 q136 :);
     (Mist.Rule.bridge_pn q8 q6 false q119 q120 (Mist.Rule.bridge_nn q8 q15 true q138 q422) :)
   have q425 := Tropic.Step.prod_nz Mist.kit q21 q30 q33 rfl q275 q424
   have q426 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) q31) (Real.log q33)) false (Mist.Rule.log_mul _ _ _ rfl q425)
   have q427 := Tropic.Lin.ofGood _ _ _ q41 _ _ _ (@Tropic.spot_intro _ q42 36 _ 1289 rfl rfl) q426
   have q436 := fun (q428 : Tropic.Good Mist.kit true true q23) => have q429 := (Tropic.Step.prod_sign Mist.kit q21 q25 q27 (@Eq.refl ℝ q27) false true (Classical.byContradiction q256) (Mist.Rule.bridge_nn q25 q23 true q370 q428) :);
     have q430 := (@Iff.mpr (Tropic.Good Mist.kit true true q17) (Tropic.Good Mist.kit true true q19) q196 (Mist.Rule.bridge_nn q19 q27 true q199 q429) :); have q431 := (@Iff.mp (Tropic.Good Mist.kit true true q17)
     (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true q121) q430 :); have q432 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q11 q22 1 rfl true) q431 :); have q433 := (Tropic.Step.prod_sign Mist.kit q11 q10 q12
     (@Eq.refl ℝ q12) true false q432 (Tropic.Step.pow_even Mist.kit q3 q10 1 rfl) :); have q434 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q433 q136 :);
     (Mist.Rule.bridge_pn q8 q6 false q119 q120 (Mist.Rule.bridge_nn q8 q15 true q138 q434) :)
   have q437 := Tropic.Lin.ofGood _ _ true q41 true _ _ q103 (Mist.Rule.bridge_lr q23 q33 false q369 q436)
   have q438 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1289 36)) q427 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 38))) q437
   have q445 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (eval (y E) P)
   have q446 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q3 q35 1 rfl false) (@And.left _ _ (@Model.rho_basic _ w P))
   have q447 := Tropic.Step.prod_sign Mist.kit q2 q35 q36 (@Eq.refl ℝ q36) false false (And.left q445) q446
   have q448 := Tropic.Step.prod_sign _ _ _ _ rfl false false q447 (Tropic.Step.pow_even Mist.kit q4 q38 4 rfl)
   have q458 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q42 _ (@Tropic.Lin.rscale _ q42 _ _ q44 _ _ q73 1 32 (@Mist.Rule.log_pow q4 32)) 6) _ (@Tropic.Lin.rzPlus _ q42 _ (@Tropic.Lin.rzTimes _ q42 _ q47 6) _
     (@Tropic.Lin.rzTimes _ q42 _ q50 6))
   have q459 := Tropic.Lin.rzPlus _ _ _ q212 _ (@Tropic.Lin.rzTimes _ q42 _ (@Tropic.Lin.radd _ q42 _ _ q107 _ _ (@Tropic.spot_intro _ q42 8 _ 1289 rfl rfl) _ _ q61 rfl) 3)
   have q460 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q42 _ (Tropic.Lin.rzNeg _ _ _ q54) 6) _ q459
   have q461 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q458 _ q460) _ (@Tropic.Lin.rzPlus _ q42 _ (@Tropic.Lin.rzPlus _ q42 _ (@Tropic.Lin.rzTimes _ q42 _ q63 3) _ q348) _ (@Tropic.Lin.rzPlus _ q42 _ q217 _
     (@Tropic.Lin.rzPlus _ q42 _ q221 _ q72)))
   have q462 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q42 _ q181 181) _ (@Tropic.Lin.rzPlus _ q42 _ (Tropic.Lin.rzTimes _ _ _ q83 2) _ (@Tropic.Lin.rscale _ q42 _ _ (@Tropic.spot_intro _ q42 24 _ 1289 rfl rfl) _ _ q107 1 3
     (@Mist.Rule.log_pow q11 3)))
   have q463 := Tropic.Lin.rzPlus _ _ _ q462 _ (@Tropic.Lin.rzPlus _ q42 _ q228 _ (Tropic.Lin.rzPlus _ _ _ q94 _ q95))
   have q464 := Tropic.Lin.rzPlus _ _ _ q463 _ (@Tropic.Lin.rzPlus _ q42 _ (@Tropic.Lin.rzPlus _ q42 _ q85 _ (@Tropic.Lin.rzPlus _ q42 _ (Tropic.Lin.radd _ _ _ _ q86 _ _ q87 _ _ q88 q89) _ q100)) _ (@Tropic.Lin.rzPlus _ q42 _ q355 _ q357))
   have q465 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q461 _ q464)
   have q466 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1289 7)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q53 q186) 178
   have q467 := Tropic.Lin.plus _ _ _ _ _ q465 _ (Tropic.Lin.plus _ _ _ _ _ q466 _ q235)
   have q468 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 42))) q190 181
   have q469 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q237 _ q238) _ (Tropic.Lin.plus _ _ _ _ _ q239 _ q468)
   have q470 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Int.cast E.a * eval (x E) P)
   have q471 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (Int.cast E.a) (eval (x E) P)
   have q477 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro _ q42 36 _ 1289 rfl rfl) q426
   have q478 := Tropic.Lin.ofGood _ _ true q9 true _ _ q103 (Mist.Rule.bridge_lr q23 q33 false q369 q436)
   have q479 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1289 36)) q477 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 38))) q478
   have q504 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q16 q4)) (Tropic.Op.leSub Mist.kit q16 q4) (@And.left _ _ (@Geo.v_coeff E w))
   have q510 := fun (q1 : (¬1 ≤ q2 * q3 ^ 3 * q4 ^ 8 :)) => have q443 := (fun (q441 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q39)) => have q442 := (@Iff.mpr (1 ≤ q2 * q3 ^ 3 * q4 ^ 8 :) (Tropic.Good Mist.kit true true
     (Tropic.Op.sub Mist.kit q8 q39)) (Tropic.Op.leSub Mist.kit q8 q39) q441 :); (q1 q442 :) :); have q452 := (fun (q327 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q30 q28)) => have q379 := (fun
     (q362 : Tropic.Good Mist.kit false false q2) => have q365 := (@Iff.mpr (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit q2 2)) (Tropic.Good Mist.kit false false q2) q364 q362 :); have q366 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q28) (Tropic.Good Mist.kit true true (Tropic.Op.pow Mist.kit q2 2)) (Mist.Rule.eq_sign _ _ true q363) (Tropic.Step.of_zero _ _ true q365) :); have q367 := (Mist.Rule.bridge_nn q30 q28 true
     (Tropic.Step.of_zero _ _ true q327) q366 :); have q368 := (Tropic.Step.prod_sign Mist.kit q21 q30 q33 (@Eq.refl ℝ q33) false true (Classical.byContradiction q256) q367 :); have q371 := (Mist.Rule.bridge_nn q25 q23 true q370
     (Mist.Rule.bridge_nn q23 q33 true q369 q368) :); have q372 := (Tropic.Step.prod_sign Mist.kit q21 q25 q27 (@Eq.refl ℝ q27) false true (Classical.byContradiction q256) q371 :); have q373 := (@Iff.mpr (Tropic.Good Mist.kit true true q17)
     (Tropic.Good Mist.kit true true q19) q196 (Mist.Rule.bridge_nn q19 q27 true q199 q372) :); have q374 := (@Iff.mp (Tropic.Good Mist.kit true true q17) (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true q121) q373 :);
     have q375 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q11 q22 1 rfl true) q374 :); have q376 := (Tropic.Step.prod_sign Mist.kit q11 q10 q12 (@Eq.refl ℝ q12) true false q375 (Tropic.Step.pow_even Mist.kit q3 q10 1 rfl) :);
     have q377 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q376 q136 :); (Mist.Rule.bridge_pn q8 q6 false q119 q120 (Mist.Rule.bridge_nn q8 q15 true q138 q377) :) :); have q387 := (Tropic.Step.prod_nz Mist.kit q2 q35 q36 rfl q379 q386 :);
     have q388 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q35)) q37) true (Mist.Rule.log_mul _ _ _ rfl q387) :); have q389 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1289 49))) (Tropic.Lin.ofGood _ _ _ q41 _ _ _ q331 q388) 2 :); have q396 := (Tropic.Step.prod_nz Mist.kit q36 q38 q39 (@Eq.refl ℝ q39) q387 q395 :); have q397 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q37 (Real.log q38)) q40) true (Mist.Rule.log_mul _ _ _ rfl q396) :); have q398 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 53)))
     (Tropic.Lin.ofGood _ _ _ q41 _ _ _ q342 q397) 2 :); have q399 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q41 _ q361) _ (Tropic.Lin.plus _ _ _ _ _ q389 _ q398) :); have q412 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit q31 (Real.log q28)) true (Mist.Rule.bridge_eq _ _ q327) :); have q413 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 31))) q411 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 56))) (Tropic.Lin.ofGood _ _ _ q41 _ _ _ q352 q412) :); have q439 := (Tropic.Lin.plus _ _ _ _ _ q410 _ (Tropic.Lin.plus _ _ _ _ _ q413 _ q438) :); have q440 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q399 _ q404) _ q439 :); have q450 := (fun (q444 : Tropic.Good Mist.kit true true q39) => Tropic.Step.prod_nz Mist.kit q36 q38 q39 (@Eq.refl ℝ q39) q387 q395 (Tropic.Step.sign_zero _ _ q448 q444) :);
     (Tropic.Lin.finish Mist.kit q42 true q41 true (Tropic.Pack.spot (Nat.pow 1289 55)) q328 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 46)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 2)) 3))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 47)) (Tropic.Pack.spot (Nat.pow 1289 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 48))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1289 49)) (Tropic.Pack.spot (Nat.pow 1289 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 48)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 1289 51)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 1)) 8))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 50)) (Tropic.Pack.spot
     (Nat.pow 1289 51))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 52))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 53)) (Tropic.Pack.spot (Nat.pow 1289 54)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 52)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 55)) (Tropic.Pack.spot (Nat.pow 1289 54))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1289 7))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 1289 2)) 2)))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 9)) (Tropic.Pack.spot (Nat.pow 1289 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 10)))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 11)) (Tropic.Pack.spot (Nat.pow 1289 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 10))))) 3)))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 1)) 3)))) 3)
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 12)) (Tropic.Pack.spot (Nat.pow 1289 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 14)))) 3)) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 15)) (Tropic.Pack.spot (Nat.pow 1289 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 14))))) 3) (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 17)) (Tropic.Pack.spot (Nat.pow 1289 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7)))) 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 21))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 42))
     (Tropic.Pack.spot (Nat.pow 1289 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7)))) 5) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 22)) (Tropic.Pack.spot (Nat.pow 1289 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 23)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 1289 9)) 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 25))
     (Tropic.Pack.spot (Nat.pow 1289 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 23)) (Tropic.Pack.spot (Nat.pow 1289 27))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1289 28))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 29)) (Tropic.Pack.spot (Nat.pow 1289 30)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 31)) (Tropic.Pack.spot (Nat.pow 1289 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 21)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 56)) (Tropic.Pack.spot (Nat.pow 1289 57))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 34)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 1289 23)) (Tropic.Pack.spot (Nat.pow 1289 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 35)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 1289 36)) (Tropic.Pack.spot (Nat.pow 1289 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 35))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 38)) (Tropic.Pack.spot
     (Nat.pow 1289 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 26))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 58)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 1289 47)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 57)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 58)))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1289 49))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 53))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 7)) 6) (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 1289 11)) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 15)) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 17))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 42))) 5) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 22))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 25))) (Tropic.Pack.spot (Nat.pow 1289 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 56)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 1289 36)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 38))))))) q440 1 (@Tropic.checked _ q42 _ 1289 rfl rfl) (Mist.Rule.bridge_s q8 q39 false q443 q450) :) :); have q453 := (Mist.Rule.bridge_eq _ _
     (Tropic.Op.maxComp Mist.kit q28 q29 q452) :); have q454 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q31 q32) true q453 :); have q455 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
     (@Tropic.spot_intro _ q42 32 _ 1289 rfl rfl) q454 :); have q456 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 32))) q455 (Tropic.Pack.spot (Nat.pow 1289 36)) (@Tropic.Lin.ofGood _ q42 _ q9 _ _ _
     (@Tropic.spot_intro _ q42 36 _ 1289 rfl rfl) q426) :); have q483 := (fun (q457 : Tropic.Good Mist.kit false false q16) => have q472 := (Tropic.Step.prod_sign _ _ _ q34 rfl _ _ (Tropic.Step.of_zero Mist.kit q16 true q457) q125 :);
     have q473 := (@Iff.mpr (Tropic.Good Mist.kit true true q29) (Tropic.Good Mist.kit true true q34) (Mist.Rule.eq_sign _ _ true q471) q472 :); have q474 := (Tropic.Step.sign_zero Mist.kit q29 (And.left q470) q473 :);
     have q475 := (Tropic.Step.of_zero Mist.kit q32 true (Mist.Rule.log_z _ q474) :); have q476 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 33))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q98 q475)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 32))) q455 :); have q480 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q326 _ q295) _ (Tropic.Lin.plus _ _ _ _ _ q476 _ q479) :); have q481 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q467 _ q469) _ q480 :); (Tropic.Lin.finish Mist.kit q42 true q9 true (Tropic.Pack.spot (Nat.pow 1289 6)) (Tropic.spot_intro Mist.kit q42 6 q9 1289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 1289 1)) 32))) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 2)) (Tropic.Pack.spot (Nat.pow 1289 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1289 3))))) 6) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 4)) (Tropic.Pack.spot (Nat.pow 1289 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 3)))) 6)))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 6)) (Tropic.Pack.spot (Nat.pow 1289 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7))))) 6)
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 2)) 2)))) 3) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 9)) (Tropic.Pack.spot (Nat.pow 1289 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 10)))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 11)) (Tropic.Pack.spot (Nat.pow 1289 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 10))))) 3) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 1)) 3)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 1289 12)) (Tropic.Pack.spot (Nat.pow 1289 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 14)))) 3))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 1289 15)) (Tropic.Pack.spot (Nat.pow 1289 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 14))))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1289 17)) (Tropic.Pack.spot (Nat.pow 1289 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7)))) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 20)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 21))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 42)) (Tropic.Pack.spot (Nat.pow 1289 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1289 7)))) 181) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 22)) (Tropic.Pack.spot (Nat.pow 1289 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 23)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 9)) 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1289 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 25)) (Tropic.Pack.spot (Nat.pow 1289 26))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1289 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 23)) (Tropic.Pack.spot (Nat.pow 1289 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 28))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 29)) (Tropic.Pack.spot (Nat.pow 1289 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 28))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 31)) (Tropic.Pack.spot (Nat.pow 1289 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1289 32)) (Tropic.Pack.spot (Nat.pow 1289 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 34)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 23)) (Tropic.Pack.spot
     (Nat.pow 1289 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 35)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 36)) (Tropic.Pack.spot (Nat.pow 1289 37)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 35))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 38)) (Tropic.Pack.spot (Nat.pow 1289 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 26)))))))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 7)) 178) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 4))) 6))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 1289 11)) 3) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 15)) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 17))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 42))) 181)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 22))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 25)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 1289 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 33))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 32)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 36)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 38))))))) q481 5 (@Tropic.checked _ q42 _ 1289 rfl rfl) (Mist.Rule.bridge_s q8 q6 false q119 q304) :) :);
     have q484 := (Tropic.Step.prod_nz Mist.kit q16 q11 q34 rfl q483 q157 :); have q485 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16) (Real.log q11)) (Real.log q34)) false
     (Mist.Rule.log_mul _ _ _ rfl q484) :); have q486 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro _ q42 40 _ 1289 rfl rfl) q485 :); have q487 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 38))) q478 (Tropic.Pack.spot (Nat.pow 1289 40)) q486 :); have q488 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q326 _ q295) _ (Tropic.Lin.plus _ _ _ _ _ q456 _ q487) :); have q491 := (fun
     (q179 : ¬Tropic.Good Mist.kit true false (Real.log q16)) => have q192 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q75 (@Tropic.Step.sign_cover _ _ q179) :); have q193 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 19))) q192 _ q191 :); have q194 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q176 _ q178) _ q193 :); have q489 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q188 _ q194) _ q488 :);
     (Tropic.Lin.finish Mist.kit q42 true q9 true (Tropic.Pack.spot (Nat.pow 1289 6)) (Tropic.spot_intro Mist.kit q42 6 q9 1289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 1)) 32))) 4)
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 2)) (Tropic.Pack.spot (Nat.pow 1289 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 3))))) 4)
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 4)) (Tropic.Pack.spot (Nat.pow 1289 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 3)))) 4))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 6)) (Tropic.Pack.spot (Nat.pow 1289 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7))))) 4) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 2)) 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 1289 9)) (Tropic.Pack.spot (Nat.pow 1289 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 10)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 11)) (Tropic.Pack.spot (Nat.pow 1289 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 10))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 1)) 3)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 12))
     (Tropic.Pack.spot (Nat.pow 1289 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 14)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1289 15)) (Tropic.Pack.spot (Nat.pow 1289 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 14))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 17)) (Tropic.Pack.spot
     (Nat.pow 1289 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 21)))))
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 42)) (Tropic.Pack.spot (Nat.pow 1289 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7)))) 120))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 22)) (Tropic.Pack.spot (Nat.pow 1289 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 23)))) 2) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 9)) 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 20)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1289 24)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 25)) (Tropic.Pack.spot (Nat.pow 1289 26))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 23)) (Tropic.Pack.spot (Nat.pow 1289 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 28))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 29)) (Tropic.Pack.spot (Nat.pow 1289 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1289 31)) (Tropic.Pack.spot (Nat.pow 1289 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 21))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 32))
     (Tropic.Pack.spot (Nat.pow 1289 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 34)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 23)) (Tropic.Pack.spot (Nat.pow 1289 34)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 35)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 36)) (Tropic.Pack.spot (Nat.pow 1289 37))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 35))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 38)) (Tropic.Pack.spot (Nat.pow 1289 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 26))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 19)) (Tropic.Pack.spot (Nat.pow 1289 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 39))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 40)) (Tropic.Pack.spot (Nat.pow 1289 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 39))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 33))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 41)))))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 7)) 118)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 4))) 4)
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 11)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 15)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 17))) 2))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 19))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 42))) 120)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 22))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 31)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 32))) (Tropic.Pack.spot (Nat.pow 1289 36))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 38))) (Tropic.Pack.spot
     (Nat.pow 1289 40)))))) q489 3 (@Tropic.checked _ q42 _ 1289 rfl rfl) (Mist.Rule.bridge_s q8 q6 false q119 q304) :) :); have q492 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q75 (Classical.byContradiction q491) :);
     have q493 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1289 19)) q492 119 :); have q503 := (fun (q494 : Tropic.Good Mist.kit true true q16) => have q495 := (Tropic.Step.prod_sign _ _ _ q34 rfl _ _ q494 q125 :);
     have q496 := (@Iff.mpr (Tropic.Good Mist.kit true true q29) (Tropic.Good Mist.kit true true q34) (Mist.Rule.eq_sign _ _ true q471) q495 :); have q497 := (Tropic.Step.sign_zero Mist.kit q29 (And.left q470) q496 :);
     have q498 := (Tropic.Step.of_zero Mist.kit q32 true (Mist.Rule.log_z _ q497) :); have q499 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 33))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q98 q498)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 32))) q455 :); have q500 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q326 _ q295) _ (Tropic.Lin.plus _ _ _ _ _ q499 _ q479) :); have q501 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q467 _ q469) _ q500 :); (Tropic.Lin.finish Mist.kit q42 true q9 true (Tropic.Pack.spot (Nat.pow 1289 6)) (Tropic.spot_intro Mist.kit q42 6 q9 1289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 1289 1)) 32))) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 2)) (Tropic.Pack.spot (Nat.pow 1289 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1289 3))))) 6) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 4)) (Tropic.Pack.spot (Nat.pow 1289 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 3)))) 6)))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 6)) (Tropic.Pack.spot (Nat.pow 1289 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7))))) 6)
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 2)) 2)))) 3) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 9)) (Tropic.Pack.spot (Nat.pow 1289 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 10)))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 11)) (Tropic.Pack.spot (Nat.pow 1289 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 10))))) 3) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 1)) 3)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 1289 12)) (Tropic.Pack.spot (Nat.pow 1289 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 14)))) 3))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 1289 15)) (Tropic.Pack.spot (Nat.pow 1289 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 14))))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1289 17)) (Tropic.Pack.spot (Nat.pow 1289 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7)))) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 20)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 21))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 42)) (Tropic.Pack.spot (Nat.pow 1289 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1289 7)))) 181) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 22)) (Tropic.Pack.spot (Nat.pow 1289 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 23)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 9)) 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1289 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 25)) (Tropic.Pack.spot (Nat.pow 1289 26))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1289 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 23)) (Tropic.Pack.spot (Nat.pow 1289 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 28))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 29)) (Tropic.Pack.spot (Nat.pow 1289 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 28))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 31)) (Tropic.Pack.spot (Nat.pow 1289 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1289 32)) (Tropic.Pack.spot (Nat.pow 1289 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 34)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 23)) (Tropic.Pack.spot
     (Nat.pow 1289 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 35)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 36)) (Tropic.Pack.spot (Nat.pow 1289 37)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 35))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 38)) (Tropic.Pack.spot (Nat.pow 1289 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 26)))))))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 7)) 178) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 4))) 6))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 1289 11)) 3) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 15)) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 17))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 42))) 181)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 22))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 25)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 1289 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 33))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1289 32)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 36)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 38))))))) q501 5 (@Tropic.checked _ q42 _ 1289 rfl rfl) (Mist.Rule.bridge_s q8 q6 false q119 q304) :) :);
     have q505 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q74 (Mist.Rule.bridge_lr q16 q4 false q504 q503) :); have q506 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 18))) q505 120 :);
     have q507 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q176 _ q178) _ (Tropic.Lin.plus _ _ _ _ _ q493 _ q506) :); have q508 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q166 _ q507) _ q488 :);
     (Tropic.Lin.finish Mist.kit q42 true q9 true (Tropic.Pack.spot (Nat.pow 1289 6)) (@Tropic.spot_intro _ _ 6 _ 1289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 1)) 32))) 4) (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 2)) (Tropic.Pack.spot (Nat.pow 1289 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 3))))) 4) (Tropic.Pack.times
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 4)) (Tropic.Pack.spot (Nat.pow 1289 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 3)))) 4))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 6)) (Tropic.Pack.spot (Nat.pow 1289 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7))))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 2)) 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 1289 9)) (Tropic.Pack.spot (Nat.pow 1289 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 10)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 1289 11)) (Tropic.Pack.spot (Nat.pow 1289 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 10))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 1289 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 1)) 3)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 12)) (Tropic.Pack.spot
        (Nat.pow 1289 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 14)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 15))
        (Tropic.Pack.spot (Nat.pow 1289 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 14))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 17)) (Tropic.Pack.spot (Nat.pow 1289 16)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 18)) (Tropic.Pack.spot (Nat.pow 1289 1))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 1289 19)))) 120) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 21))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 22)) (Tropic.Pack.spot (Nat.pow 1289 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 23)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 9)) 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 20)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 1289 24)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 25)) (Tropic.Pack.spot (Nat.pow 1289 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 27))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 23)) (Tropic.Pack.spot (Nat.pow 1289 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 28))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 29)) (Tropic.Pack.spot (Nat.pow 1289 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 31))
        (Tropic.Pack.spot (Nat.pow 1289 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 21))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 32)) (Tropic.Pack.spot
        (Nat.pow 1289 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 34)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 23)) (Tropic.Pack.spot (Nat.pow 1289 34))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 1289 35)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 36)) (Tropic.Pack.spot (Nat.pow 1289 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 35)))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 38)) (Tropic.Pack.spot (Nat.pow 1289 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 26)))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 19)) (Tropic.Pack.spot (Nat.pow 1289 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 39))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 1289 40)) (Tropic.Pack.spot (Nat.pow 1289 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 39))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 33)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 1289 41)))))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 7))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 4))) 4)
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 11)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 15)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 1289 17))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1289 19)) 119) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 18))) 120)))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 22))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1289 29)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 1289 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1289 32))) (Tropic.Pack.spot (Nat.pow 1289 36))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 1289 38))) (Tropic.Pack.spot (Nat.pow 1289 40)))))) q508 3 (@Tropic.checked _ q42 _ 1289 rfl rfl) (Mist.Rule.bridge_s q8 q6 false q119 q304) :)
   exact Classical.byContradiction q510)

lemma xy_jump (hne : P ≠ 0) (hp : E.rho w P * E.slack w ^ 32 < 1) :
    (x E).Jump P 0 ∧ (y E).Jump P 0 := by
  simp only [jump_zero_iff, ← w.v.pos_iff]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v w) (eval (x E) P)
   let q3 := DFunLike.coe (World.v w) (eval (y E) P)
   have q5 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
   let q7 := Geo.slack E w
   have q8 := Tropic.Step.pow_odd Mist.kit q7 (Tropic.Op.pow Mist.kit q7 3) 1 rfl false
   let q11 : ℝ := Tropic.Step.one Mist.kit
   let q12 := Model.rho E.toModel w P
   have q13 := @Iff.mp (q12 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q11)) (Tropic.Op.leSub Mist.kit q12 q11) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
   have q15 := fun (q10 : ¬Tropic.Good Mist.kit true false q11) => Mist.Rule.bridge_np q12 q11 true q13 q10 (@And.left _ _ (@Model.rho_basic _ w P))
   have q16 := @Iff.mp (1 ≤ q7) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q7)) (Tropic.Op.leSub Mist.kit q11 q7) (And.left (Geo.slack_basic E w))
   have q18 := fun (q9 : ¬Tropic.Good Mist.kit true false q7) => Mist.Rule.bridge_np q11 q7 true q16 q9 (Classical.byContradiction q15)
   have q19 := @Eq.refl ℝ (Tropic.Op.mul Mist.kit (Tropic.Op.mul Mist.kit q2 (Tropic.Op.pow Mist.kit q12 2)) (Tropic.Op.pow Mist.kit q7 3))
   have q20 := Tropic.Step.pow_even Mist.kit q12 (Tropic.Op.pow Mist.kit q12 2) 1 rfl
   have q23 := Tropic.Op.leSub Mist.kit q11 (Tropic.Op.mul Mist.kit (Tropic.Op.mul Mist.kit q2 (Tropic.Op.pow Mist.kit q12 2)) (Tropic.Op.pow Mist.kit q7 3))
   have q24 := @Iff.mp (1 ≤ q2 * q12 ^ 2 * q7 ^ 3 :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 (Tropic.Op.mul Mist.kit (Tropic.Op.mul Mist.kit q2 (Tropic.Op.pow Mist.kit q12 2)) (Tropic.Op.pow Mist.kit q7 3)))) q23
     (x_lower hne hp)
   have q26 := fun (q6 : Tropic.Good Mist.kit true true q2) => have q21 := (Tropic.Step.prod_sign _ _ (Tropic.Op.pow Mist.kit q12 2) (Tropic.Op.mul Mist.kit q2 (Tropic.Op.pow Mist.kit q12 2)) rfl _ false q6 q20 :);
     have q22 := (Tropic.Step.prod_sign _ _ _ _ q19 true _ q21 (Iff.mpr q8 (Classical.byContradiction q18)) :); have q25 := (Mist.Rule.bridge_nn q11 (Tropic.Op.mul Mist.kit (Tropic.Op.mul Mist.kit q2 (Tropic.Op.pow Mist.kit q12 2))
     (Tropic.Op.pow Mist.kit q7 3)) true q24 q22 :); (Tropic.Step.pos_one _ q25 :)
   have q27 := @Iff.mpr (0 < q2) (¬Tropic.Good Mist.kit true true q2) q5 q26
   have q28 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q3
   let q31 : ℝ := Tropic.Op.mul Mist.kit q3 (Tropic.Op.pow Mist.kit q12 3)
   have q32 := Tropic.Step.pow_odd Mist.kit q12 (Tropic.Op.pow Mist.kit q12 3) 1 rfl false
   have q33 := Iff.mpr q32 (@And.left _ _ (@Model.rho_basic _ w P))
   have q35 := Tropic.Step.pow_even Mist.kit q7 (Tropic.Op.pow Mist.kit q7 8) 4 rfl
   have q37 := Tropic.Op.leSub Mist.kit q11 (Tropic.Op.mul Mist.kit q31 (Tropic.Op.pow Mist.kit q7 8))
   have q38 := @Iff.mp (1 ≤ q3 * q12 ^ 3 * q7 ^ 8 :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 (Tropic.Op.mul Mist.kit q31 (Tropic.Op.pow Mist.kit q7 8)))) q37 (y_lower hne hp)
   have q40 := fun (q1 : ¬(0 < q2 ∧ 0 < q3)) => have q30 := (fun (q4 : ¬Tropic.Good Mist.kit true true q3) => have q29 := (@Iff.mpr (0 < q3) (¬Tropic.Good Mist.kit true true q3) q28 q4 :); (q1 (And.intro q27 q29) :) :);
     have q34 := (Tropic.Step.prod_sign _ _ _ q31 (@Eq.refl ℝ q31) _ _ (Classical.byContradiction q30) q33 :); have q36 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q34 q35 :); have q39 := (Mist.Rule.bridge_nn q11
     (Tropic.Op.mul Mist.kit q31 (Tropic.Op.pow Mist.kit q7 8)) true q38 q36 :); (Tropic.Step.pos_one _ q39 :)
   exact Classical.byContradiction q40)

lemma u_local (hp : E.rho w P * E.slack w ^ 32 < 1) :
    (u E).Reg P ∧
      w.v ((u E).eval P) ≤ E.rho w P * E.slack w ^ 12 ∧
      E.rho w P ≤ w.v ((u E).eval P) * E.slack w ^ 12 := by
  rcases eq_or_ne P 0 with rfl|hne
  · exact ⟨reg_u E, by simp [(jump_u E).van.eval_eq]⟩
  obtain ⟨hx,hy⟩ := xy_jump hne hp
  rw [u, eval_div hx.reg hy]
  refine ⟨hx.reg.over hy, ?_⟩
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v w) (eval (x E) P / eval (y E) P)
   let q3 := Model.rho E.toModel w P
   let q4 := Geo.slack E w
   let q5 : ℝ := Tropic.Op.pow Mist.kit q4 12
   let q6 : ℝ := Tropic.Op.mul Mist.kit q3 q5
   let q7 := Real.log q6
   let q8 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q7
   let q9 : ℝ := Tropic.Op.pow Mist.kit q3 2
   let q10 := DFunLike.coe (World.v w) (eval (x E) P)
   let q11 : ℝ := Tropic.Op.mul Mist.kit q10 q9
   let q12 := Real.log q11
   let q13 : ℝ := Tropic.Op.pow Mist.kit q4 3
   let q14 : ℝ := Tropic.Op.pow Mist.kit q3 3
   let q15 := DFunLike.coe (World.v w) (eval (y E) P)
   let q16 : ℝ := Tropic.Op.mul Mist.kit q15 q14
   let q17 := Real.log q16
   let q18 : ℝ := Tropic.Op.pow Mist.kit q4 8
   let q19 : ℝ := Tropic.Op.mul Mist.kit q11 q13
   let q20 : ℝ := Tropic.Step.one Mist.kit
   let q21 : ℝ := Tropic.Op.mul Mist.kit q16 q18
   let q22 : ℝ := Tropic.Op.div Mist.kit q10 q15
   let q23 : ℝ := Tropic.Op.mul Mist.kit q2 q5
   let q24 : ℝ := Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q23)
   let q25 : (Tropic.Basis Mist.kit) := { base := 547, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4)
                                            (Tropic.fork Mist.kit 2 (fun h => Real.log q3) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                            (Real.log q3) (Real.log q5)) q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 7 (fun h => Real.log q2) (Tropic.fork Mist.kit 8 (fun h =>
                                            Real.log q9) fun h => Real.log q10)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q9)) fun h =>
                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q9)) q12) (Tropic.fork Mist.kit 12 (fun h => q12) (Tropic.fork Mist.kit 13 (fun h => Real.log q13) fun h =>
                                            Tropic.Op.sub Mist.kit q12 (Real.log q13)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h =>
                                            Tropic.Op.add Mist.kit (Real.log q15) (Real.log q14)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q14)) q17) fun h => q17)))))
                                            (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q18) fun h => Tropic.Op.add Mist.kit q12 (Real.log q13))
     (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q12 (Real.log q13)) (Real.log q19)) (Tropic.fork Mist.kit 23 (fun h => Real.log q19) fun h => Tropic.Op.sub Mist.kit (Real.log q20) (Real.log q19))))
     (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit q17 (Real.log q18)) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q18))
     (Real.log q21)) (Tropic.fork Mist.kit 28 (fun h => Real.log q21) fun h => Tropic.Op.sub Mist.kit (Real.log q20) (Real.log q21))))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log
     (Tropic.Op.inv Mist.kit q15)) fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log (Tropic.Op.inv Mist.kit q15))) (Tropic.fork Mist.kit 33 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log (Tropic.Op.inv Mist.kit q15))) (Real.log q22)) fun h => Real.log q22))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Tropic.Op.add Mist.kit
     (Real.log q2) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q5)) (Real.log q23)) (Tropic.fork Mist.kit 37 (fun h => Real.log q23) (Tropic.fork Mist.kit 38 (fun h => q24) fun h =>
     Tropic.Op.sub Mist.kit q17 (Real.log q18)))))) }
   have q26 := Tropic.spot_intro Mist.kit q25 2 (Real.log q3) 547 rfl rfl
   have q27 := Tropic.spot_intro Mist.kit q25 0 (Real.log q5) 547 rfl rfl
   have q28 := Tropic.spot_intro Mist.kit q25 3 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) 547 rfl rfl
   have q29 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5))
   have q30 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q26 _ _ q27 _ _ q28 q29)
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 547 rfl rfl) 1 12 (@Mist.Rule.log_pow q4 12)) 6) _
     (Tropic.Lin.rzTimes _ _ _ q30 6)
   have q32 := Tropic.spot_intro Mist.kit q25 7 (Real.log q2) 547 rfl rfl
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 6 q8 547 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 5 q7 547 rfl rfl) _ _ q32 (Tropic.Op.subRow Mist.kit (Real.log q2) q7)
   have q34 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q33) 6
   have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzTimes _ q25 _ (@Tropic.Lin.rscale _ q25 _ _ (@Tropic.spot_intro _ q25 8 _ 547 rfl rfl) _ _ q26 1 2 (@Mist.Rule.log_pow q3 2)) 6)
   have q36 := Tropic.spot_intro Mist.kit q25 4 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7) 547 rfl rfl
   have q37 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7
   have q38 := Tropic.Lin.radd _ _ _ _ q36 _ _ (Tropic.spot_intro Mist.kit q25 5 q7 547 rfl rfl) _ _ q28 q37
   have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q38 6) _ q35
   have q40 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 9 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 8 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 10 _ 547 rfl rfl) rfl)) 6
   have q41 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.rscale _ q25 _ _ (@Tropic.spot_intro _ q25 13 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 1 _ 547 rfl rfl) 1 3 (@Mist.Rule.log_pow q4 3))) 8
   have q42 := Tropic.spot_intro Mist.kit q25 12 q12 547 rfl rfl
   have q43 := Tropic.spot_intro Mist.kit q25 11 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q9)) q12) 547 rfl rfl
   have q44 := Tropic.spot_intro Mist.kit q25 10 (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q9)) 547 rfl rfl
   have q45 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q9)) q12
   have q46 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q43 _ _ q42 _ _ q44 q45) 6
   have q47 := Tropic.Lin.rzPlus _ _ _ q40 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q41)
   have q48 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.rscale _ q25 _ _ (@Tropic.spot_intro _ q25 15 _ 547 rfl rfl) _ _ q26 1 3 (@Mist.Rule.log_pow q3 3))) 6
   have q49 := Tropic.Lin.rzPlus _ _ _ q48 _ (@Tropic.Lin.rzTimes _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 16 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 15 _ 547 rfl rfl) _ _
     (@Tropic.spot_intro _ q25 17 _ 547 rfl rfl) rfl) 6)
   have q50 := Tropic.spot_intro Mist.kit q25 13 (Real.log q13) 547 rfl rfl
   have q51 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q25 14 _ 547 rfl rfl) _ _ q50 _ _ q42 (Tropic.Op.subRow Mist.kit q12 (Real.log q13))
   have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q51 7) _ q49
   have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q39) _ (Tropic.Lin.rzPlus _ _ _ q47 _ q52)
   have q54 := Tropic.spot_intro Mist.kit q25 19 q17 547 rfl rfl
   have q55 := Tropic.spot_intro Mist.kit q25 18 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q14)) q17) 547 rfl rfl
   have q56 := Tropic.spot_intro Mist.kit q25 17 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q14)) 547 rfl rfl
   have q57 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q14)) q17
   have q58 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q55 _ _ q54 _ _ q56 q57)
   have q59 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.rscale _ q25 _ _ (@Tropic.spot_intro _ q25 20 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 1 _ 547 rfl rfl) 1 8 (@Mist.Rule.log_pow q4 8))) 6
   have q60 := Tropic.Lin.rzPlus _ _ _ q59 _ (@Tropic.Lin.radd _ q25 q12 _ q42 _ _ q50 _ _ (@Tropic.spot_intro _ q25 21 _ 547 rfl rfl) rfl)
   have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q58 6) _ q60
   have q62 := Tropic.spot_intro Mist.kit q25 25 (Real.log q20) 547 rfl rfl
   have q63 := Tropic.spot_intro Mist.kit q25 24 (Tropic.Op.sub Mist.kit (Real.log q20) (Real.log q19)) 547 rfl rfl
   have q64 := Tropic.spot_intro Mist.kit q25 23 (Real.log q19) 547 rfl rfl
   have q65 := Tropic.Op.subRow Mist.kit (Real.log q20) (Real.log q19)
   have q66 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ q25 q17 _ q54 _ _ (@Tropic.spot_intro _ q25 20 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 26 _ 547 rfl rfl) rfl) 6
   have q67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q63 _ _ q64 _ _ q62 q65) _ q66
   have q68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 22 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 23 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 21 _ 547 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q67
   have q69 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 27 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 28 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 26 _ 547 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) 6
   have q70 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 30 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 16 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 31 _ 547 rfl rfl)
     (@Mist.Rule.log_inv q15))) 6
   have q71 := Tropic.spot_intro Mist.kit q25 29 (Tropic.Op.sub Mist.kit (Real.log q20) (Real.log q21)) 547 rfl rfl
   have q72 := Tropic.spot_intro Mist.kit q25 28 (Real.log q21) 547 rfl rfl
   have q73 := Tropic.Op.subRow Mist.kit (Real.log q20) (Real.log q21)
   have q74 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q71 _ _ q72 _ _ q62 q73) 6
   have q75 := Tropic.Lin.rzPlus _ _ _ q69 _ (Tropic.Lin.rzPlus _ _ _ q74 _ q70)
   have q76 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 33 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 34 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 32 _ 547 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) 6
   have q77 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q25 _ _ q32 _ _ (@Tropic.spot_intro _ q25 34 _ 547 rfl rfl) (@Mist.Rule.eq_log q2 q22 (@Mist.Abs.div _ _ _ _ _)))
   have q78 := Tropic.Lin.rzPlus _ _ _ q76 _ (Tropic.Lin.rzTimes _ _ _ q77 6)
   have q79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 9 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 30 _ 547 rfl rfl) _ _
     (@Tropic.spot_intro _ q25 32 _ 547 rfl rfl) rfl) 6) _ q78
   have q80 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q61 _ q68) _ (Tropic.Lin.rzPlus _ _ _ q75 _ q79)
   have q81 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q53 _ q80)
   have q82 := Tropic.spot_intro Mist.kit q25 31 (Tropic.Step.zero Mist.kit) 547 rfl rfl
   have q83 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q84 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 31))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q82 q83) 6
   have q90 := @Iff.mp (q3 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q20)) (Tropic.Op.leSub Mist.kit q3 q20) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
   have q92 := fun (q89 : ¬Tropic.Good Mist.kit true false q20) => Mist.Rule.bridge_np q3 q20 true q90 q89 (@And.left _ _ (@Model.rho_basic _ w P))
   have q93 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q20 q4)) (Tropic.Op.leSub Mist.kit q20 q4) (And.left (Geo.slack_basic E w))
   have q95 := fun (q88 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q20 q4 true q93 q88 (Classical.byContradiction q92)
   have q96 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q4 q13 1 rfl false) (Classical.byContradiction q95)
   have q97 := @Iff.mp (1 ≤ q10 * q3 ^ 2 * q4 ^ 3 :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q20 q19)) (Tropic.Op.leSub Mist.kit q20 q19) (x_lower hne hp)
   have q99 := fun (q85 : Tropic.Good Mist.kit false false q3) => have q86 := (@Iff.mpr (Tropic.Good Mist.kit false false q9) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q9 1 rfl) q85 :);
     have q87 := (Tropic.Step.prod_sign _ q10 _ q11 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q9 true q86) :); have q98 := (Mist.Rule.bridge_nn q20 q19 true q97
     (Tropic.Step.prod_sign _ _ _ _ rfl true _ q87 q96) :); (Tropic.Step.pos_one _ q98 :)
   have q101 := Tropic.Step.prod_sign Mist.kit q10 q9 q11 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.pow_even Mist.kit q3 q9 1 rfl)
   have q106 := fun (q100 : Tropic.Good Mist.kit false false q5) => have q102 := (@Iff.mp (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q5 11 rfl) q100 :);
     have q103 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q4 q13 1 rfl true) (Tropic.Step.of_zero Mist.kit q4 true q102) :); have q104 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q101 q103 :);
     (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q20 q19 true q97 q104) :)
   have q107 := Tropic.Step.prod_nz Mist.kit q3 q5 q6 rfl q99 q106
   have q108 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7) true (Mist.Rule.log_mul _ _ _ rfl q107)
   have q109 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 4))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q36 q108) 6
   have q110 := Tropic.Lin.plus _ _ _ _ _ q81 _ (Tropic.Lin.plus _ _ _ _ _ q84 _ q109)
   have q115 := fun (q111 : Tropic.Good Mist.kit false false q10) => have q112 := (Tropic.Step.prod_sign Mist.kit q10 q9 q11 (@Eq.refl ℝ q11) true false (Tropic.Step.of_zero Mist.kit q10 true q111)
     (Tropic.Step.pow_even Mist.kit q3 q9 1 rfl) :); have q113 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q112 q96 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q20 q19 true q97 q113) :)
   have q120 := fun (q116 : Tropic.Good Mist.kit false false q9) => have q117 := (Tropic.Step.prod_sign _ q10 _ q11 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q9 true q116) :);
     have q118 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q117 q96 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q20 q19 true q97 q118) :)
   have q121 := Tropic.Step.prod_nz Mist.kit q10 q9 q11 rfl q115 q120
   have q122 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q9)) q12) true (Mist.Rule.log_mul _ _ _ rfl q121)
   have q123 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 11))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q43 q122) 6
   have q126 := fun (q124 : Tropic.Good Mist.kit true true q11) => have q125 := (Mist.Rule.bridge_nn q20 q19 true q97 (Tropic.Step.prod_sign _ _ _ _ rfl _ _ q124 q96) :); (Tropic.Step.pos_one _ q125 :)
   have q127 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q13)) (Tropic.Op.leSub Mist.kit q11 q13) (x_upper E w P)
   have q128 := Tropic.Lin.ofGood _ _ true q8 true _ _ (@Tropic.spot_intro _ q25 14 _ 547 rfl rfl) (Mist.Rule.bridge_lr q11 q13 false q127 q126)
   have q129 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 14))) q128 7
   have q131 := Tropic.Step.inv_good Mist.kit q15 (Tropic.Op.inv Mist.kit q15) rfl true true
   have q132 := Tropic.Step.inv_good Mist.kit q15 (Tropic.Op.inv Mist.kit q15) rfl false false
   have q134 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q3 q14 1 rfl false) (@And.left _ _ (@Model.rho_basic _ w P))
   have q137 := Tropic.Step.prod_sign _ q15 _ q16 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q134
   have q138 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q16 q18)) (Tropic.Op.leSub Mist.kit q16 q18) (y_upper E w P)
   have q139 := fun (q136 : ¬Tropic.Good Mist.kit true false q18) => Mist.Rule.bridge_np q16 q18 true q138 q136 q137
   have q141 := @Iff.mp (1 ≤ q15 * q3 ^ 3 * q4 ^ 8 :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q20 q21)) (Tropic.Op.leSub Mist.kit q20 q21) (y_lower hne hp)
   have q143 := fun (q130 : Tropic.Good Mist.kit false false q15) => have q133 := (Iff.mp q131 (Tropic.Step.of_zero _ _ true (Iff.mpr q132 q130)) :); have q135 := (Tropic.Step.prod_sign _ _ _ q16 (@Eq.refl ℝ q16) _ _ q133 q134 :);
     have q140 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q135 (Classical.byContradiction q139) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q20 q21 true q141 q140) :)
   have q145 := Tropic.Step.prod_sign Mist.kit q3 q5 q6 rfl false false (@And.left _ _ (@Model.rho_basic _ w P)) (Tropic.Step.pow_even Mist.kit q4 q5 6 rfl)
   have q149 := fun (q144 : Tropic.Good Mist.kit false false q14) => have q146 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q3 q14 1 rfl true) (Tropic.Step.of_zero Mist.kit q14 true q144) :);
     have q147 := (Tropic.Step.prod_sign Mist.kit q3 q5 q6 (@Eq.refl ℝ q6) true false q146 (Tropic.Step.pow_even Mist.kit q4 q5 6 rfl) :); (Tropic.Step.prod_nz Mist.kit q3 q5 q6 rfl q99 q106 (Tropic.Step.sign_zero _ _ q145 q147) :)
   have q150 := Tropic.Step.prod_nz Mist.kit q15 q14 q16 rfl q143 q149
   have q151 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q14)) q17) false (Mist.Rule.log_mul _ _ _ rfl q150)
   have q152 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 547 18)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q55 q151) 6
   have q153 := Tropic.Lin.plus _ _ _ _ _ q123 _ (Tropic.Lin.plus _ _ _ _ _ q129 _ q152)
   have q159 := fun (q154 : Tropic.Good Mist.kit false false q13) => have q155 := (@Iff.mp (Tropic.Good Mist.kit false false q13) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q13 2 rfl) q154 :);
     have q156 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q4 q13 1 rfl true) (Tropic.Step.of_zero Mist.kit q4 true q155) :); have q157 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q101 q156 :);
     (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q20 q19 true q97 q157) :)
   have q160 := Tropic.Step.prod_nz Mist.kit q11 q13 q19 (@Eq.refl ℝ q19) q121 q159
   have q161 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q12 (Real.log q13)) (Real.log q19)) false (Mist.Rule.log_mul _ _ _ rfl q160)
   have q162 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro _ q25 22 _ 547 rfl rfl) q161
   have q163 := Tropic.Step.of_zero Mist.kit (Real.log q20) false Real.log_one
   have q164 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 547 25)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q62 q163) 7
   have q165 := Mist.Rule.bridge_lr q20 q19 false q97 (Tropic.Step.pos_one Mist.kit)
   have q166 := Tropic.Lin.plus _ _ _ _ _ q164 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 24))) (Tropic.Lin.ofGood _ _ true q8 true _ _ q63 q165)
   have q167 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 547 22)) q162 _ q166
   have q173 := fun (q168 : Tropic.Good Mist.kit false false q18) => have q169 := (@Iff.mp (Tropic.Good Mist.kit false false q18) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q18 7 rfl) q168 :);
     have q170 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q4 q13 1 rfl true) (Tropic.Step.of_zero Mist.kit q4 true q169) :); have q171 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q101 q170 :);
     (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q20 q19 true q97 q171) :)
   have q174 := Tropic.Step.prod_nz Mist.kit q16 q18 q21 (@Eq.refl ℝ q21) q150 q173
   have q175 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q18)) (Real.log q21)) false (Mist.Rule.log_mul _ _ _ rfl q174)
   have q176 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro _ q25 27 _ 547 rfl rfl) q175
   have q177 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 547 27)) q176 6
   have q178 := Mist.Rule.bridge_lr q20 q21 false q141 (Tropic.Step.pos_one Mist.kit)
   have q179 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 29))) (Tropic.Lin.ofGood _ _ true q8 true _ _ q71 q178) 6
   have q184 := fun (q180 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit q15)) => have q181 := (Tropic.Step.prod_sign _ _ _ q16 rfl _ _ (@Iff.mp _ _ q131 (@Tropic.Step.of_zero _ _ _ q180)) q134 :);
     have q182 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q181 (Classical.byContradiction q139) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q20 q21 true q141 q182) :)
   have q185 := Tropic.Step.prod_nz Mist.kit q10 (Tropic.Op.inv Mist.kit q15) q22 (Tropic.Op.divRow Mist.kit q10 q15) q115 q184
   have q186 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q10 q15) q185
   have q187 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log (Tropic.Op.inv Mist.kit q15))) (Real.log q22)) false q186
   have q188 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro _ q25 33 _ 547 rfl rfl) q187
   have q189 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 547 33)) q188 6
   have q190 := Tropic.Lin.plus _ _ _ _ _ q177 _ (Tropic.Lin.plus _ _ _ _ _ q179 _ q189)
   have q191 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q110 _ q153) _ (Tropic.Lin.plus _ _ _ _ _ q167 _ q190)
   let q194 : ℝ := Tropic.Op.sub Mist.kit q3 q23
   have q197 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (eval (x E) P)
   have q198 := Tropic.Step.inv_good Mist.kit q15 (Tropic.Op.inv Mist.kit q15) rfl true false
   have q199 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (eval (y E) P)
   have q200 := Tropic.Step.prod_sign Mist.kit q10 (Tropic.Op.inv Mist.kit q15) q22 (Tropic.Op.divRow Mist.kit q10 q15) false false (And.left q197) (Iff.mpr q198 (And.left q199))
   have q201 := @Mist.Abs.div ℂ Complex.instField (World.v w) (eval (x E) P) (eval (y E) P)
   have q204 := fun (q196 : Tropic.Good Mist.kit false false q2) => have q202 := (@Iff.mp (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true q201)
     (Tropic.Step.of_zero Mist.kit q2 true q196) :); (Tropic.Step.prod_nz Mist.kit q10 (Tropic.Op.inv Mist.kit q15) q22 (Tropic.Op.divRow Mist.kit q10 q15) q115 q184 (Tropic.Step.sign_zero _ _ q200 q202) :)
   have q205 := @Iff.mpr (Tropic.Good Mist.kit true false q2) (Tropic.Good Mist.kit true false q22) (Mist.Rule.eq_sign _ _ false q201) q200
   have q206 := Tropic.Step.prod_sign Mist.kit q2 q5 q23 (@Eq.refl ℝ q23) false false q205 (Tropic.Step.pow_even Mist.kit q4 q5 6 rfl)
   have q208 := fun (q195 : Tropic.Good Mist.kit true true q23) => Tropic.Step.prod_nz Mist.kit q2 q5 q23 rfl q204 q106 (Tropic.Step.sign_zero _ _ q206 q195)
   have q210 := Tropic.spot_intro Mist.kit q25 38 q24 547 rfl rfl
   have q211 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ q32 _ _ q27 _ _ (@Tropic.spot_intro _ q25 35 _ 547 rfl rfl) rfl)) 6
   have q212 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q25 _ (@Tropic.Lin.rscale _ q25 _ _ q27 _ _ (@Tropic.spot_intro _ q25 1 _ 547 rfl rfl) 1 12 (@Mist.Rule.log_pow q4 12)) 6) _ q211
   have q213 := Tropic.spot_intro Mist.kit q25 37 (Real.log q23) 547 rfl rfl
   have q214 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q23)
   have q215 := Tropic.Lin.radd _ _ _ _ q210 _ _ q213 _ _ q26 q214
   have q216 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q215) 6
   have q217 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.rscale _ q25 _ _ (@Tropic.spot_intro _ q25 8 _ 547 rfl rfl) _ _ q26 1 2 (@Mist.Rule.log_pow q3 2))) 6
   have q218 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 36 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 37 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 35 _ 547 rfl rfl)
     (@Tropic.Op.subRow _ _ _)) 6) _ (Tropic.Lin.rzPlus _ _ _ q216 _ q217)
   have q219 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 9 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 8 _ 547 rfl rfl) _ _ q44 rfl) 6) _ (@Tropic.Lin.rzTimes _ q25 _
     (@Tropic.Lin.rzNeg _ q25 _ (Tropic.Lin.radd _ _ _ _ q43 _ _ q42 _ _ q44 q45)) 6)
   have q220 := Tropic.Lin.rzPlus _ _ _ q51 _ (@Tropic.Lin.rzTimes _ q25 _ (@Tropic.Lin.rscale _ q25 _ _ (@Tropic.spot_intro _ q25 15 _ 547 rfl rfl) _ _ q26 1 3 (@Mist.Rule.log_pow q3 3)) 6)
   have q221 := Tropic.Lin.rzPlus _ _ _ q219 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q220)
   have q222 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q212 _ q218) _ q221
   have q223 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 16 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 15 _ 547 rfl rfl) _ _ q56 rfl)) 6
   have q224 := Tropic.Lin.rzPlus _ _ _ q223 _ (@Tropic.Lin.rzTimes _ q25 _ (Tropic.Lin.radd _ _ _ _ q55 _ _ q54 _ _ q56 q57) 6)
   have q225 := Tropic.spot_intro Mist.kit q25 20 (Real.log q18) 547 rfl rfl
   have q226 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q25 39 _ 547 rfl rfl) _ _ q225 _ _ q54 (Tropic.Op.subRow Mist.kit q17 (Real.log q18))
   have q227 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ q25 q12 _ q42 _ _ q50 _ _ (@Tropic.spot_intro _ q25 21 _ 547 rfl rfl) rfl) 7
   have q228 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q226 6) _ q227
   have q229 := Tropic.Lin.rzPlus _ _ _ q224 _ (Tropic.Lin.rzPlus _ _ _ q59 _ q228)
   have q230 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 22 _ 547 rfl rfl) _ _ q64 _ _ (@Tropic.spot_intro _ q25 21 _ 547 rfl rfl) (@Tropic.Op.subRow _ _ _))) 7
   have q231 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q25 _ (Tropic.Lin.radd _ _ _ _ q63 _ _ q64 _ _ q62 q65) 7) _ (@Tropic.Lin.rzTimes _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 30 _ 547 rfl rfl) _ _
     (@Tropic.spot_intro _ q25 16 _ 547 rfl rfl) _ _ q82 (@Mist.Rule.log_inv q15)) 6)
   have q232 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 9 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 30 _ 547 rfl rfl) _ _
     (@Tropic.spot_intro _ q25 32 _ 547 rfl rfl) rfl)) 6
   have q233 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 33 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 34 _ 547 rfl rfl) _ _ (@Tropic.spot_intro _ q25 32 _ 547 rfl rfl)
     (@Tropic.Op.subRow _ _ _)) 6) _ (@Tropic.Lin.rzTimes _ q25 _ (@Tropic.Lin.req _ q25 _ _ q32 _ _ (@Tropic.spot_intro _ q25 34 _ 547 rfl rfl) (@Mist.Rule.eq_log q2 q22 q201)) 6)
   have q234 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q230 _ q231) _ (Tropic.Lin.rzPlus _ _ _ q232 _ q233)
   have q235 := Tropic.Lin.rzPlus _ _ _ q222 _ (Tropic.Lin.rzPlus _ _ _ q229 _ q234)
   have q236 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q237 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 547 31)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q82 q236) 6
   have q238 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q235) _ q237
   have q239 := Tropic.spot_intro Mist.kit q25 36 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q5)) (Real.log q23)) 547 rfl rfl
   have q240 := Tropic.Step.prod_nz Mist.kit q2 q5 q23 rfl q204 q106
   have q241 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q5)) (Real.log q23)) true (Mist.Rule.log_mul _ _ _ rfl q240)
   have q242 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 36))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q239 q241) 6
   have q243 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q9)) q12) false (Mist.Rule.log_mul _ _ _ rfl q121)
   have q244 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 547 11)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q43 q243) 6
   have q245 := Tropic.Lin.ofGood _ _ true q24 true _ _ (@Tropic.spot_intro _ q25 14 _ 547 rfl rfl) (Mist.Rule.bridge_lr q11 q13 false q127 q126)
   have q246 := Tropic.Lin.plus _ _ _ _ _ q244 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 14))) q245
   have q247 := Tropic.Lin.plus _ _ _ _ _ q238 _ (Tropic.Lin.plus _ _ _ _ _ q242 _ q246)
   have q248 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q14)) q17) true (Mist.Rule.log_mul _ _ _ rfl q150)
   have q249 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 18))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q55 q248) 6
   have q253 := fun (q250 : Tropic.Good Mist.kit true true q16) => have q251 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ q250 (Classical.byContradiction q139) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q20 q21 true q141 q251) :)
   have q254 := Tropic.Lin.ofGood _ _ true q24 true _ _ (@Tropic.spot_intro _ q25 39 _ 547 rfl rfl) (Mist.Rule.bridge_lr q16 q18 false q138 q253)
   have q255 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 39))) q254 6
   have q256 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 547 22)) (@Tropic.Lin.ofGood _ q25 _ q24 _ _ _ (@Tropic.spot_intro _ q25 22 _ 547 rfl rfl) q161) 7
   have q257 := Tropic.Lin.plus _ _ _ _ _ q249 _ (Tropic.Lin.plus _ _ _ _ _ q255 _ q256)
   have q258 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 547 25)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q62 q163) 7
   have q259 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 24))) (Tropic.Lin.ofGood _ _ true q24 true _ _ q63 q165) 7
   have q260 := Tropic.spot_intro Mist.kit q25 33 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log (Tropic.Op.inv Mist.kit q15))) (Real.log q22)) 547 rfl rfl
   have q261 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log (Tropic.Op.inv Mist.kit q15))) (Real.log q22)) true q186
   have q262 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 33))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q260 q261) 6
   have q263 := Tropic.Lin.plus _ _ _ _ _ q258 _ (Tropic.Lin.plus _ _ _ _ _ q259 _ q262)
   have q264 := Tropic.Lin.plus _ _ _ _ _ q247 _ (Tropic.Lin.plus _ _ _ _ _ q257 _ q263)
   have q266 := fun (q209 : ¬Tropic.Good Mist.kit true true q24) => Tropic.Lin.finish Mist.kit q25 true q24 true (Tropic.Pack.spot (Nat.pow 547 38)) q210 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 1)) 12))) 6)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 7)) (Tropic.Pack.spot (Nat.pow 547 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 35))))) 6)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 36)) (Tropic.Pack.spot (Nat.pow 547 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 35)))) 6) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 38)) (Tropic.Pack.spot (Nat.pow 547 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 2))))) 6) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 2)) 2)))) 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 9)) (Tropic.Pack.spot (Nat.pow 547 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 10)))) 6) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 547 11)) (Tropic.Pack.spot (Nat.pow 547 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 10))))) 6)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 547 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 1)) 3)))) 8) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 14)) (Tropic.Pack.spot
     (Nat.pow 547 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 12)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 547 2)) 3))) 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 16)) (Tropic.Pack.spot (Nat.pow 547 15)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 17))))) 6) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 18)) (Tropic.Pack.spot (Nat.pow 547 19))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 547 17)))) 6)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 1)) 8)))) 6)
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 39)) (Tropic.Pack.spot (Nat.pow 547 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 19)))) 6) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 12)) (Tropic.Pack.spot (Nat.pow 547 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 21)))) 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 22)) (Tropic.Pack.spot (Nat.pow 547 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 21))))) 7) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 24)) (Tropic.Pack.spot (Nat.pow 547 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 25)))) 7) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 547 30)) (Tropic.Pack.spot (Nat.pow 547 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 31)))) 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 547 9)) (Tropic.Pack.spot (Nat.pow 547 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 32))))) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 547 33)) (Tropic.Pack.spot (Nat.pow 547 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 32)))) 6) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 7)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 547 34)))) 6)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 31)) 6)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 36))) 6) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 547 11)) 6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 18))) 6) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 39))) 6) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 22)) 7))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 25)) 7) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 24))) 7) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 33))) 6))))) q264 5 (@Tropic.checked _ q25 _ 547 rfl rfl) q209
   have q268 := fun (q193 : ¬Tropic.Good Mist.kit true true q194) => Mist.Rule.bridge_s _ _ false q193 q208 (Classical.byContradiction q266)
   have q269 := @Iff.mpr _ (Tropic.Good Mist.kit true true q194) (Tropic.Op.leSub Mist.kit q3 q23) (Classical.byContradiction q268)
   have q274 := fun (q272 : Tropic.Good Mist.kit true true q6) => Tropic.Step.prod_nz Mist.kit q3 q5 q6 rfl q99 q106 (Tropic.Step.sign_zero _ _ q145 q272)
   have q276 := fun (q1 : (¬(q2 ≤ q3 * q4 ^ 12 ∧ q3 ≤ q2 * q4 ^ 12) :)) => have q271 := (fun (q192 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) => have q270 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
     (Tropic.Op.sub Mist.kit q2 q6)) (Tropic.Op.leSub Mist.kit q2 q6) q192 :); (q1 (And.intro q270 q269) :) :);
     (Tropic.Lin.finish Mist.kit q25 true q8 true (Tropic.Pack.spot (Nat.pow 547 6)) (@Tropic.spot_intro _ _ 6 _ 547 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 1)) 12))) 6) (Tropic.Pack.times (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 2)) (Tropic.Pack.spot (Nat.pow 547 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 3))))) 6)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 4)) (Tropic.Pack.spot (Nat.pow 547 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 3)))) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 6)) (Tropic.Pack.spot (Nat.pow 547 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 7))))) 6) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 547 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 2)) 2))) 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 547 9)) (Tropic.Pack.spot (Nat.pow 547 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 10))))) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 11))
        (Tropic.Pack.spot (Nat.pow 547 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 10)))) 6) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 13)) 1) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 1)) 3)))) 8))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 14)) (Tropic.Pack.spot (Nat.pow 547 13))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 547 12)))) 7) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 547 2)) 3)))) 6) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 16)) (Tropic.Pack.spot (Nat.pow 547 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 17)))) 6)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 18)) (Tropic.Pack.spot (Nat.pow 547 19))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 547 17))))) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 547 1)) 8)))) 6) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 12)) (Tropic.Pack.spot (Nat.pow 547 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 21)))))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 22)) (Tropic.Pack.spot (Nat.pow 547 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 547 24)) (Tropic.Pack.spot (Nat.pow 547 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 25)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 19))
        (Tropic.Pack.spot (Nat.pow 547 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 26)))) 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 547 27)) (Tropic.Pack.spot (Nat.pow 547 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 26))))) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 29))
        (Tropic.Pack.spot (Nat.pow 547 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 25)))) 6) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 30)) (Tropic.Pack.spot
        (Nat.pow 547 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 31))))) 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 9)) (Tropic.Pack.spot (Nat.pow 547 30)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 32)))) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 33)) (Tropic.Pack.spot (Nat.pow 547 34)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 32))))) 6) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 547 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 34))))) 6)))))) (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 31))) 6) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 4))) 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 547 11))) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 14))) 7) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 18)) 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 547 22)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 25)) 7) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 24))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 27)) 6)
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 547 29))) 6) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 547 33)) 6))))) q191 5 (@Tropic.checked _ q25 _ 547 rfl rfl)
        (Mist.Rule.bridge_s q2 q6 false q271 q274) :)
   exact Classical.byContradiction q276)

lemma param_local (hp : E.rho w (Q-P) * E.slack w ^ 32 < 1) :
    (param E P).Reg Q ∧
      w.v ((param E P).eval Q) ≤ E.rho w (Q-P) * E.slack w ^ 12 ∧
      E.rho w (Q-P) ≤ w.v ((param E P).eval Q) * E.slack w ^ 12 := by
  simpa only [param, reg_shift, eval_shift, ← sub_eq_add_neg] using u_local hp

lemma param_jump (hp : E.rho w (Q-P) * E.slack w ^ 32 < 1) (hne : Q ≠ P) :
    (param E P).Jump Q 0 := by
  rw [jump_zero_iff, ← w.v.pos_iff]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v w) (eval (param E P) Q)
   have q3 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
   let q5 := Model.rho E.toModel w (Q - P)
   have q6 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q5
   have q7 := @sub_ne_zero Pt instNormedAddCommGroupPt.toAddGroup Q P
   let q8 : ℝ := Tropic.Op.mul Mist.kit q2 (Tropic.Op.pow Mist.kit (Geo.slack E w) 12)
   have q9 := And.right (@And.right _ _ (@param_local E w P Q hp))
   have q10 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q8)) (Tropic.Op.leSub Mist.kit q5 q8) q9
   have q14 := fun (q11 : ¬Tropic.Good Mist.kit true false (Tropic.Op.pow Mist.kit (Geo.slack E w) 12)) => have q12 := (Tropic.Step.prod_sign Mist.kit q2 (Tropic.Op.pow Mist.kit (Geo.slack E w) 12) q8 rfl false true (@And.left _ _
     (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ q11) :); (@Iff.mp (0 < q5) (¬Tropic.Good Mist.kit true true q5) q6 (Model.rho_pos E.toModel w (Iff.mpr q7 hne)) (Mist.Rule.bridge_nn q5 q8 true q10 q12) :)
   have q17 := fun (q4 : Tropic.Good Mist.kit true true q2) => have q15 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ q4 (Classical.byContradiction q14) :);
     (@Iff.mp (0 < q5) (¬Tropic.Good Mist.kit true true q5) q6 (Model.rho_pos E.toModel w (Iff.mpr q7 hne)) (Mist.Rule.bridge_nn q5 q8 true q10 q15) :)
   have q18 := @Iff.mpr (0 < q2) (¬Tropic.Good Mist.kit true true q2) q3 q17
   exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q18))

lemma rho_nsmul {d : ℕ} (hs : E.slack w ≤ M)
    (hn : w.loss d ≤ M) (hd : 1 ≤ w.v (d:ℂ) * M)
    (hp : E.rho w P * M ^ 2 < 1) :
    E.rho w P ≤ E.rho w (d • P) * M := by
  cases w with
  | fin e =>
    rw [E.rho_exact _ d (by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1
                             let q2 := Model.rho E.toModel (World.fin e) P
                             let q3 := DFunLike.coe (World.v (World.fin e)) (Nat.cast d)
                             let q4 : ℝ := Tropic.Op.pow Mist.kit q2 4
                             let q5 : ℝ := Tropic.Op.mul Mist.kit q3 M
                             let q6 : ℝ := Tropic.Step.one Mist.kit
                             let q7 : ℝ := Tropic.Op.mul Mist.kit q2 (Tropic.Op.pow Mist.kit M 2)
                             let q8 := Real.log q7
                             let q9 : ℝ := Tropic.Op.sub Mist.kit (Real.log q6) q8
                             have q10 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q2)
                                                                         (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                                         Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                         (Real.log M)) (Real.log q5)) fun h => Real.log q5))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                               (Real.log q6) (Real.log q5)) fun h => Real.log q6) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.pow Mist.kit M 2)) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log
                               (Tropic.Op.pow Mist.kit M 2)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q8) fun h =>
                               q8) (Tropic.fork Mist.kit 14 (fun h => q9) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)))) }) 0 (Real.log q4) 89 rfl rfl
                             have q11 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q2)
                                                                         (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                                         Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                         (Real.log M)) (Real.log q5)) fun h => Real.log q5))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                               (Real.log q6) (Real.log q5)) fun h => Real.log q6) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.pow Mist.kit M 2)) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log
                               (Tropic.Op.pow Mist.kit M 2)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q8) fun h =>
                               q8) (Tropic.fork Mist.kit 14 (fun h => q9) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)))) }) 1 (Real.log q2) 89 rfl rfl
                             have q12 := Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ (Mist.Rule.log_pow q2 4)
                             have q13 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) 2
                             have q14 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q2)
                                                                         (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                                         Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                         (Real.log M)) (Real.log q5)) fun h => Real.log q5))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                               (Real.log q6) (Real.log q5)) fun h => Real.log q6) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.pow Mist.kit M 2)) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log
                               (Tropic.Op.pow Mist.kit M 2)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q8) fun h =>
                               q8) (Tropic.fork Mist.kit 14 (fun h => q9) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)))) }) 2 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) 89 rfl rfl
                             have q15 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q2)
                                                                         (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                                         Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                         (Real.log M)) (Real.log q5)) fun h => Real.log q5))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                               (Real.log q6) (Real.log q5)) fun h => Real.log q6) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.pow Mist.kit M 2)) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log
                               (Tropic.Op.pow Mist.kit M 2)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q8) fun h =>
                               q8) (Tropic.fork Mist.kit 14 (fun h => q9) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)))) }) 3 (Real.log q3) 89 rfl rfl
                             have q16 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q4)
                             have q17 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q10 _ _ q15 q16) 2
                             have q18 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q2)
                                                                         (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                                         Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                         (Real.log M)) (Real.log q5)) fun h => Real.log q5))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                               (Real.log q6) (Real.log q5)) fun h => Real.log q6) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.pow Mist.kit M 2)) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log
                               (Tropic.Op.pow Mist.kit M 2)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q8) fun h =>
                               q8) (Tropic.fork Mist.kit 14 (fun h => q9) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)))) }) 6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))
                               (Real.log q5)) 89 rfl rfl
                             have q19 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q2)
                                                                         (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                                         Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                         (Real.log M)) (Real.log q5)) fun h => Real.log q5))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                               (Real.log q6) (Real.log q5)) fun h => Real.log q6) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.pow Mist.kit M 2)) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log
                               (Tropic.Op.pow Mist.kit M 2)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q8) fun h =>
                               q8) (Tropic.fork Mist.kit 14 (fun h => q9) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)))) }) 7 (Real.log q5) 89 rfl rfl
                             have q20 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q2)
                                                                         (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                                         Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                         (Real.log M)) (Real.log q5)) fun h => Real.log q5))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                               (Real.log q6) (Real.log q5)) fun h => Real.log q6) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.pow Mist.kit M 2)) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log
                               (Tropic.Op.pow Mist.kit M 2)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q8) fun h =>
                               q8) (Tropic.fork Mist.kit 14 (fun h => q9) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)))) }) 5 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) 89 rfl rfl
                             have q21 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q5)
                             have q22 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 q21)
                             have q23 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q2)
                                                                         (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                                         Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                         (Real.log M)) (Real.log q5)) fun h => Real.log q5))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                               (Real.log q6) (Real.log q5)) fun h => Real.log q6) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.pow Mist.kit M 2)) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log
                               (Tropic.Op.pow Mist.kit M 2)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q8) fun h =>
                               q8) (Tropic.fork Mist.kit 14 (fun h => q9) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)))) }) 8 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q5)) 89 rfl rfl
                             have q24 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q2)
                                                                         (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                                         Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                         (Real.log M)) (Real.log q5)) fun h => Real.log q5))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                               (Real.log q6) (Real.log q5)) fun h => Real.log q6) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.pow Mist.kit M 2)) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log
                               (Tropic.Op.pow Mist.kit M 2)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q8) fun h =>
                               q8) (Tropic.fork Mist.kit 14 (fun h => q9) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)))) }) 9 (Real.log q6) 89 rfl rfl
                             have q25 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q5)
                             have q26 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q23 _ _ q19 _ _ q24 q25) 2
                             have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q22 2) _ q26
                             have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ _ _ _ q15 _ _ (@Tropic.spot_intro _ _ 4 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 89 rfl rfl) rfl) 2) _ q27
                             have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q13 _ q17) _ q28
                             have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 10 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 89 rfl rfl) 1 2 (@Mist.Rule.log_pow M 2)) _ (@Tropic.Lin.rzNeg _ _ _
                               (@Tropic.Lin.radd _ _ _ _ q11 _ _ (@Tropic.spot_intro _ _ 10 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 11 _ 89 rfl rfl) rfl))
                             have q31 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 14 q9 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 13 q8 89 rfl rfl) _ _ q24 (Tropic.Op.subRow Mist.kit (Real.log q6) q8)
                             have q32 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q6)
                             have q33 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 15 _ 89 rfl rfl) _ _ q24 _ _ q11 q32
                             have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) _ (Tropic.Lin.rzTimes _ _ _ q33 7)
                             have q35 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q2)
                                                                         (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                                         Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                         (Real.log M)) (Real.log q5)) fun h => Real.log q5))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                               (Real.log q6) (Real.log q5)) fun h => Real.log q6) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.pow Mist.kit M 2)) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log
                               (Tropic.Op.pow Mist.kit M 2)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q8) fun h =>
                               q8) (Tropic.fork Mist.kit 14 (fun h => q9) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)))) }) 12 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log
                               (Tropic.Op.pow Mist.kit M 2))) q8) 89 rfl rfl
                             have q36 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q2)
                                                                         (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                                         Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                         (Real.log M)) (Real.log q5)) fun h => Real.log q5))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                               (Real.log q6) (Real.log q5)) fun h => Real.log q6) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.pow Mist.kit M 2)) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log
                               (Tropic.Op.pow Mist.kit M 2)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q8) fun h =>
                               q8) (Tropic.fork Mist.kit 14 (fun h => q9) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)))) }) 13 q8 89 rfl rfl
                             have q37 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q2)
                                                                         (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                                         Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                         (Real.log M)) (Real.log q5)) fun h => Real.log q5))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                               (Real.log q6) (Real.log q5)) fun h => Real.log q6) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.pow Mist.kit M 2)) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log
                               (Tropic.Op.pow Mist.kit M 2)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q8) fun h =>
                               q8) (Tropic.fork Mist.kit 14 (fun h => q9) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)))) }) 11 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) 89 rfl rfl
                             have q38 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q8
                             have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q37 q38) _ q34
                             have q40 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q39)
                             have q49 := fun (q46 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q7)) => have q47 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q7))
                               (Tropic.Op.leSub Mist.kit q6 q7) q46 :); (@Iff.mp (q2 * M ^ 2 < 1 :) _ (Tropic.Op.ltNot Mist.kit q7 q6) hp q47 :)
                             have q50 := Tropic.Step.pow_even Mist.kit M (Tropic.Op.pow Mist.kit M 2) 1 rfl
                             have q51 := Tropic.Step.prod_sign Mist.kit q2 (Tropic.Op.pow Mist.kit M 2) q7 rfl false false (@And.left _ _ (@Model.rho_basic _ _ P)) q50
                             have q54 := @Iff.mp (1 ≤ q3 * M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q5)) (Tropic.Op.leSub Mist.kit q6 q5) hd
                             have q56 := fun (q52 : ¬Tropic.Good Mist.kit true false M) => have q53 := (Tropic.Step.prod_sign Mist.kit q3 M q5 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ q52) :);
                               (Mist.Rule.bridge_pn q6 q7 false q49 q51 (Mist.Rule.bridge_nn q6 q5 true q54 q53) :)
                             have q59 := fun (q45 : Tropic.Good Mist.kit true true q3) => have q57 := (Tropic.Step.prod_sign _ _ _ q5 rfl _ _ q45 (Classical.byContradiction q56) :);
                               (Mist.Rule.bridge_pn q6 q7 false q49 q51 (Mist.Rule.bridge_nn q6 q5 true q54 q57) :)
                             have q65 := fun (q62 : Tropic.Good Mist.kit false false q3) => have q63 := (Tropic.Step.prod_sign _ _ _ q5 rfl _ _ (Tropic.Step.of_zero Mist.kit q3 true q62) (Classical.byContradiction q56) :);
                               (Mist.Rule.bridge_pn q6 q7 false q49 q51 (Mist.Rule.bridge_nn q6 q5 true q54 q63) :)
                             have q69 := fun (q66 : Tropic.Good Mist.kit false false M) => have q67 := (Tropic.Step.prod_sign _ q3 _ q5 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit M true q66) :);
                               (Mist.Rule.bridge_pn q6 q7 false q49 q51 (Mist.Rule.bridge_nn q6 q5 true q54 q67) :)
                             have q70 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit q3 M q5 rfl q65 q69)
                             have q71 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q5)) false q70
                             have q72 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 89 6)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q18 q71) 2
                             have q74 := Mist.Rule.bridge_lr q6 q5 false q54 (Mist.Rule.bridge_pn q6 q7 false q49 q51)
                             have q75 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 8))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q23 q74) 2
                             have q76 := Tropic.Step.of_zero Mist.kit (Real.log q6) true Real.log_one
                             have q77 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 9))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q24 q76) 6
                             have q85 := Tropic.Step.pow_zero_link Mist.kit M (Tropic.Op.pow Mist.kit M 2) 1 rfl
                             have q89 := fun (q84 : Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit M 2)) => have q86 := (@Iff.mp (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit M 2))
                               (Tropic.Good Mist.kit false false M) q85 q84 :); have q87 := (Tropic.Step.prod_sign _ q3 _ q5 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit M true q86) :);
                               (Mist.Rule.bridge_pn q6 q7 false q49 q51 (Mist.Rule.bridge_nn q6 q5 true q54 q87) :)
                             have q92 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) (Tropic.Op.leSub Mist.kit q2 q6) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ P)))
                             have q97 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q2)
                                                                         (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                                         Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                         (Real.log M)) (Real.log q5)) fun h => Real.log q5))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
                               (Real.log q6) (Real.log q5)) fun h => Real.log q6) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.pow Mist.kit M 2)) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log
                               (Tropic.Op.pow Mist.kit M 2)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit M 2))) q8) fun h =>
                               q8) (Tropic.fork Mist.kit 14 (fun h => q9) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)))) }) 15 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)) 89 rfl rfl
                             have q106 := fun (q1 : (¬q2 ^ 4 < q3 :)) => have q43 := (fun (q41 : ¬Tropic.Op.le Mist.kit q3 q4) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q4 q3) q41) :); have q44 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                               (Tropic.Op.sub Mist.kit q3 q4)) (Tropic.Op.leSub Mist.kit q3 q4) (Classical.byContradiction q43) :); have q60 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q14 (Mist.Rule.bridge_lr q3 q4 false q44 q59) :);
                               have q61 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2))) q60 2 :); have q73 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q40) _
                               (Tropic.Lin.plus _ _ _ _ _ q61 _ q72) :); have q83 := (fun (q78 : Tropic.Good Mist.kit false false q2) => have q79 := (@Iff.mpr (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false q2)
                               (Tropic.Step.pow_zero_link Mist.kit q2 q4 3 rfl) q78 :); have q80 := (Mist.Rule.bridge_nn q3 q4 true q44 (Tropic.Step.of_zero Mist.kit q4 true q79) :); have q81 := (Tropic.Step.prod_sign Mist.kit q3 M q5
                               (@Eq.refl ℝ q5) true false q80 (Classical.byContradiction q56) :); (Mist.Rule.bridge_pn q6 q7 false q49 q51 (Mist.Rule.bridge_nn q6 q5 true q54 q81) :) :); have q90 := (Tropic.Step.prod_nz Mist.kit q2
                               (Tropic.Op.pow Mist.kit M 2) q7 (@Eq.refl ℝ q7) q83 q89 :); have q91 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log
                               (Tropic.Op.pow Mist.kit M 2))) q8) true (Mist.Rule.log_mul _ _ _ rfl q90) :); have q96 := (fun (q93 : Tropic.Good Mist.kit true true q2) => have q94 := (Tropic.Step.prod_sign _ _
                               (Tropic.Op.pow Mist.kit M 2) q7 rfl _ false q93 q50 :); (Tropic.Step.prod_nz Mist.kit q2 (Tropic.Op.pow Mist.kit M 2) q7 (@Eq.refl ℝ q7) q83 q89 (Tropic.Step.sign_zero _ _ q51 q94) :) :);
                               have q98 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q97 (Mist.Rule.bridge_lr q2 q6 false q92 q96) :); have q99 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 15))) q98 7 :);
                               have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 12))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q35 q91) _ q99 :); have q101 := (Tropic.Lin.plus _ _ _ _ _
                               (Tropic.Lin.plus _ _ _ _ _ q77 _ q75) _ q100 :); have q104 := (fun (q102 : Tropic.Good Mist.kit true true q7) => Tropic.Step.prod_nz Mist.kit q2 (Tropic.Op.pow Mist.kit M 2) q7 (@Eq.refl ℝ q7) q83 q89
                               (Tropic.Step.sign_zero _ _ q51 q102) :); (Tropic.Lin.finish Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4)
                                                                                                         fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) fun h => Real.log q3))
                                                                                                         (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))
                                                                                                         (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q5)) fun h =>
                                                                                                         Real.log q5))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Real.log q6)
                                                                           (Real.log q5)) fun h => Real.log q6) (Tropic.fork Mist.kit 10 (fun h => Real.log (Tropic.Op.pow Mist.kit M 2)) fun h => Tropic.Op.add Mist.kit (Real.log q2)
                                                                           (Real.log (Tropic.Op.pow Mist.kit M 2)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2)
                                                                           (Real.log (Tropic.Op.pow Mist.kit M 2))) q8) fun h => q8) (Tropic.fork Mist.kit 14 (fun h => q9) fun h => Tropic.Op.sub Mist.kit (Real.log q2)
                                                                           (Real.log q6)))) }) true q9 true (Tropic.Pack.spot (Nat.pow 89 14)) (@Tropic.spot_intro _ _ 14 _ 89 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 0)) 1) (Tropic.Pack.swap
                                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 1)) 4)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 2))
                                                                           (Tropic.Pack.spot (Nat.pow 89 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 3)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 89 3)) (Tropic.Pack.spot (Nat.pow 89 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 5)))) 2) (Tropic.Pack.plus (Tropic.Pack.times
                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 6)) (Tropic.Pack.spot (Nat.pow 89 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 89 5))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 8)) (Tropic.Pack.spot (Nat.pow 89 7))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 89 9)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 10)) 1)
                                                                           (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 4)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 1))
                                                                           (Tropic.Pack.spot (Nat.pow 89 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 89 12)) (Tropic.Pack.spot (Nat.pow 89 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 14)) (Tropic.Pack.spot (Nat.pow 89 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 9))))) (Tropic.Pack.times
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 15)) (Tropic.Pack.spot (Nat.pow 89 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 89 1)))) 7))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2))) 2) (Tropic.Pack.times (Tropic.Pack.spot
                                                                           (Nat.pow 89 6)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 9))) 6) (Tropic.Pack.times
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 8))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 12))) (Tropic.Pack.times (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 89 15))) 7)))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q101) 0 (@Tropic.checked _ _ _ 89 rfl rfl) (Mist.Rule.bridge_s q6 q7 false q49 q104) :)
                             exact Classical.byContradiction q106))]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := Model.rho E.toModel (World.fin e) P
     let q3 := DFunLike.coe (World.v (World.fin e)) (Nat.cast d)
     let q4 : ℝ := Tropic.Op.mul Mist.kit q3 q2
     let q5 := Real.log q4
     let q6 : ℝ := Tropic.Op.mul Mist.kit q4 M
     let q7 := Real.log q6
     let q8 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q7
     let q9 : ℝ := Tropic.Op.mul Mist.kit q3 M
     have q10 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q2))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) q5) fun h => q5)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit q5 (Real.log M)))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log M)) q7) fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9))
       fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 0 (Real.log q3) 31 rfl rfl
     have q11 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q2))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) q5) fun h => q5)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit q5 (Real.log M)))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log M)) q7) fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9))
       fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 1 (Real.log q2) 31 rfl rfl
     have q12 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q2))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) q5) fun h => q5)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit q5 (Real.log M)))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log M)) q7) fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9))
       fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 2 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) 31 rfl rfl
     have q13 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2))
     have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q13)
     have q15 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q2))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) q5) fun h => q5)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit q5 (Real.log M)))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log M)) q7) fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9))
       fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) q5) 31 rfl rfl
     have q16 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q2))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) q5) fun h => q5)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit q5 (Real.log M)))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log M)) q7) fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9))
       fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 4 q5 31 rfl rfl
     have q17 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) q5
     have q18 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q12 q17)
     have q19 := Tropic.Lin.radd _ _ _ _ q16 _ _ (@Tropic.spot_intro _ _ 5 _ 31 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 31 rfl rfl) rfl
     have q20 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q2))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) q5) fun h => q5)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit q5 (Real.log M)))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log M)) q7) fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9))
       fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 7 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log M)) q7) 31 rfl rfl
     have q21 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q2))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) q5) fun h => q5)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit q5 (Real.log M)))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log M)) q7) fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9))
       fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 8 q7 31 rfl rfl
     have q22 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q2))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) q5) fun h => q5)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit q5 (Real.log M)))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log M)) q7) fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9))
       fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 6 (Tropic.Op.add Mist.kit q5 (Real.log M)) 31 rfl rfl
     have q23 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log M)) q7
     have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q22 q23)
     have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 q8 31 rfl rfl) _ _ q21 _ _ q11 (Tropic.Op.subRow Mist.kit (Real.log q2) q7)
     have q26 := Tropic.Lin.radd _ _ _ _ q10 _ _ (@Tropic.spot_intro _ _ 5 _ 31 rfl rfl) _ _ (@Tropic.spot_intro _ _ 10 _ 31 rfl rfl) rfl
     have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q26
     have q28 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q2))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) q5) fun h => q5)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit q5 (Real.log M)))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log M)) q7) fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9))
       fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 11 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q9)) 31 rfl rfl
     have q29 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q2))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) q5) fun h => q5)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit q5 (Real.log M)))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log M)) q7) fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9))
       fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 12 (Real.log q9) 31 rfl rfl
     have q30 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q2))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) q5) fun h => q5)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit q5 (Real.log M)))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log M)) q7) fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9))
       fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 10 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) 31 rfl rfl
     have q31 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q9)
     have q32 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q30 q31)
     have q33 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q2))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) q5) fun h => q5)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit q5 (Real.log M)))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log M)) q7) fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9))
       fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 13 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) 31 rfl rfl
     have q34 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q2))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) q5) fun h => q5)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit q5 (Real.log M)))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log M)) q7) fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9))
       fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 14 (Real.log (Tropic.Step.one Mist.kit)) 31 rfl rfl
     have q35 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)
     have q36 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.radd _ _ _ _ q33 _ _ q29 _ _ q34 q35)
     have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q24) _ (Tropic.Lin.rzPlus _ _ _ q27 _ q36)
     have q41 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q9
     have q42 := @Iff.mp (1 ≤ q3 * M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q9)) q41 hd
     have q44 := fun (q39 : ¬Tropic.Good Mist.kit true false M) => have q40 := (Tropic.Step.prod_sign Mist.kit q3 M q9 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ q39) :);
       have q43 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q9 true q42 q40 :); (Tropic.Step.pos_one _ q43 :)
     have q47 := fun (q38 : Tropic.Good Mist.kit false false q3) => have q45 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Tropic.Step.of_zero Mist.kit q3 true q38) (Classical.byContradiction q44) :); have q46 := (Mist.Rule.bridge_nn
       (Tropic.Step.one Mist.kit) q9 true q42 q45 :); (Tropic.Step.pos_one _ q46 :)
     have q52 := Tropic.Step.prod_sign Mist.kit q3 q2 q4 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@Model.rho_basic _ _ P))
     have q53 := Tropic.Step.prod_sign _ _ _ _ rfl false _ q52 (Classical.byContradiction q44)
     have q61 := fun (q58 : Tropic.Good Mist.kit false false M) => have q59 := (Tropic.Step.prod_sign _ q3 _ q9 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit M true q58) :);
       have q60 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q9 true q42 q59 :); (Tropic.Step.pos_one _ q60 :)
     have q66 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit q3 M q9 rfl q47 q61)
     have q67 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q9)) false q66
     have q68 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
     have q69 := Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) q9 false q42 (Tropic.Step.pos_one Mist.kit)
     have q70 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q34 q68) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Lin.ofGood _ _ true q8 true _ _ q33 q69)
     have q71 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q28 q67) _ q70
     have q76 := fun (q1 : ¬q2 ≤ q3 * q2 * M) => have q51 := (fun (q49 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) => have q50 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6))
       (Tropic.Op.leSub Mist.kit q2 q6) q49 :); (q1 q50 :) :); have q55 := (fun (q48 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_pn q2 q6 false q51 q53 (Tropic.Step.of_zero Mist.kit q2 true q48) :);
       have q56 := (Tropic.Step.prod_nz Mist.kit q3 q2 q4 rfl q47 q55 :); have q57 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) q5) true (Mist.Rule.log_mul _ _ _ rfl q56) :);
       have q62 := (Tropic.Step.prod_nz Mist.kit q4 M q6 (@Eq.refl ℝ q6) q56 q61 :); have q63 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log M)) q7) true (Mist.Rule.log_mul _ _ _ rfl q62) :);
       have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q15 q57) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q20 q63) :);
       have q65 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q37) _ q64 :); have q74 := (fun (q72 : Tropic.Good Mist.kit true true q6) => Tropic.Step.prod_nz Mist.kit q4 M q6 (@Eq.refl ℝ q6) q56 q61
       (Tropic.Step.sign_zero _ _ q53 q72) :); (Tropic.Lin.finish Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2)
                                                                                fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit
                                                                                (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) q5) fun h => q5) (Tropic.fork Mist.kit 5 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit q5
                                                                                (Real.log M)))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5
                                                  (Real.log M)) q7) fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h =>
                                                  Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                  (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) true q8 true (Tropic.Pack.spot (Nat.pow 31 9)) (@Tropic.spot_intro _ _ 9 _ 31 rfl rfl)
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
                                                  (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot
                                                  (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4))
                                                  (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot
                                                  (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
                                                  (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13))
                                                  (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 31 13)))))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q71) 0 (@Tropic.checked _ _ _ 31 rfl rfl) (Mist.Rule.bridge_s q2 q6 false q51 q74) :)
     exact Classical.byContradiction q76)
  | inf s =>
    rw [E.rho_inf] at hp
    rw [E.rho_inf, E.rho_inf, map_nsmul]
    let Q := E.auto s P
    have h : ‖d • Q.up‖ = d * ‖Q‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Pt.norm_up]
      simp
    have hm : 2 ≤ M := le_trans (by simp) hs
    have eq : ‖d • Q‖ = d * ‖Q‖ := by
      simpa only [map_nsmul, pr_up, h] using
        (norm_pr (z := d • Q.up) (by rw [h]; (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q3 : ℝ := Tropic.Op.mul Mist.kit (@Nat.cast Real Real.instNatCast d) (@norm Pt (@NormedAddCommGroup.toNorm Pt instNormedAddCommGroupPt) Q)
                                              have q4 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)
                                              let q5 : ℝ := Tropic.Step.one Mist.kit
                                              let q6 : ℝ := Tropic.Op.div Mist.kit q5 (Mist.Rule.nat 2)
                                              let q7 : ℝ := Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q6)
                                              let q8 : ℝ := Tropic.Op.pow Mist.kit M 2
                                              let q9 : ℝ := Tropic.Op.mul Mist.kit ‖Q‖ q8
                                              let q10 := World.loss (World.inf s) (Nat.cast d)
                                              have q11 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 3 (Tropic.Op.sub Mist.kit
                                                (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) 47 rfl rfl
                                              have q12 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 4 (Real.log q3) 47 rfl rfl
                                              have q13 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 2 (Tropic.Op.add Mist.kit (Real.log
                                                (Nat.cast d)) (Real.log ‖Q‖)) 47 rfl rfl
                                              have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q4)
                                              have q15 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 5 (Real.log (Tropic.Op.inv Mist.kit
                                                (Mist.Rule.nat 2))) 47 rfl rfl
                                              have q16 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 6 (Real.log (Mist.Rule.nat 2)) 47 rfl rfl
                                              have q17 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 7 (Tropic.Step.zero Mist.kit) 47 rfl rfl
                                              have q18 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 (Mist.Rule.log_inv (Mist.Rule.nat 2))
                                              have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 47 rfl rfl) _ _
                                                (@Tropic.spot_intro _ _ 2 _ 47 rfl rfl) rfl) _ (Tropic.Lin.rzPlus _ _ _ q14 _ q18)
                                              have q20 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 10 (Tropic.Op.sub Mist.kit
                                                (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6)) 47 rfl rfl
                                              have q21 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 11 (Real.log q6) 47 rfl rfl
                                              have q22 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 9 (Tropic.Op.add Mist.kit (Real.log q5)
                                                (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) 47 rfl rfl
                                              have q23 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6)
                                              have q24 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q6)
                                              have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 12 q7 47 rfl rfl) _ _ q21 _ _ q12 q24
                                              have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q22 q23) _ (Tropic.Lin.rzNeg _ _ _ q25)
                                              have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 8 _ 47 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro _ _ 9 _ 47 rfl rfl) rfl)) _ q26
                                              have q28 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 1 (Real.log ‖Q‖) 47 rfl rfl
                                              have q29 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 13 (Real.log q8) 47 rfl rfl
                                              have q30 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 15 (Tropic.Op.add Mist.kit (Real.log ‖Q‖)
                                                (Real.log q8)) 47 rfl rfl
                                              have q31 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8))
                                              have q32 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q30 q31)
                                              have q33 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 16 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ _ 17 _ 47 rfl rfl) _ _ q30 (@Tropic.Op.subRow _ _ _)
                                              have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 13 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ _ 14 _ 47 rfl rfl) 1 2 (@Mist.Rule.log_pow M 2)) _
                                                (Tropic.Lin.rzPlus _ _ _ q32 _ q33)
                                              have q35 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q9)
                                              have q36 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 18 (Tropic.Op.sub Mist.kit (Real.log q5)
                                                (Real.log q9)) 47 rfl rfl
                                              have q37 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 17 (Real.log q9) 47 rfl rfl
                                              have q38 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 8 (Real.log q5) 47 rfl rfl
                                              have q39 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q36 _ _ q37 _ _ q38 q35)
                                              have q40 := Tropic.Op.subRow Mist.kit (Real.log (Mist.Rule.nat 2)) (Real.log M)
                                              have q41 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 19 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ _ 14 _ 47 rfl rfl) _ _ q16 q40
                                              have q42 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log M)
                                              have q43 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 20 (Tropic.Op.sub Mist.kit (Real.log q10)
                                                (Real.log M)) 47 rfl rfl
                                              have q44 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 14 (Real.log M) 47 rfl rfl
                                              have q45 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                          fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                          (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                          (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                          Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                          Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                          (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 21 (Real.log q10) 47 rfl rfl
                                              have q46 := Mist.Rule.eq_log _ _ (World.loss_inf s (Nat.cast d))
                                              have q47 := Tropic.Lin.req _ _ _ _ q45 _ _ (@Tropic.spot_intro _ _ 0 _ 47 rfl rfl) q46
                                              have q48 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q43 _ _ q44 _ _ q45 q42) _ q47
                                              have q49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q39 _ q41) _ q48
                                              have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q27) _ (Tropic.Lin.rzPlus _ _ _ q34 _ q49)
                                              have q51 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                              have q52 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q50) (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q17 q51)
                                              let q58 : ℝ := Tropic.Op.sub Mist.kit q5 q9
                                              let q59 := ‖DFunLike.coe (E.auto s) P‖ * M ^ 2
                                              have q62 := fun (q57 : ¬Tropic.Good Mist.kit true false q58) => have q60 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q58) (Tropic.Op.leSub Mist.kit q5 q9) (Tropic.Step.sign_cover _ _ q57) :);
                                                (@Iff.mp (q59 < 1) _ (Tropic.Op.ltNot Mist.kit q9 q5) hp q60 :)
                                              have q63 := @Mist.normNonneg Pt NormedAddCommGroup.toSeminormedAddCommGroup (DFunLike.coe (E.auto s) P)
                                              have q64 := Tropic.Step.prod_sign Mist.kit ‖Q‖ q8 q9 rfl false false q63 (Tropic.Step.pow_even Mist.kit M q8 1 rfl)
                                              have q65 := Mist.Rule.bridge_nn q5 q9 false (Classical.byContradiction q62) q64
                                              have q67 := Tropic.Step.inv_good Mist.kit (Mist.Rule.nat 2) (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)) rfl true true
                                              have q69 := fun (q66 : ¬Tropic.Good Mist.kit true false (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) => Mist.Rule.pos_nat _ (Iff.mp q67 (Tropic.Step.sign_cover _ _ q66))
                                              have q70 := Tropic.Step.prod_sign Mist.kit q5 (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)) q6 (Tropic.Op.divRow Mist.kit q5 (Mist.Rule.nat 2)) false false q65 (Classical.byContradiction q69)
                                              have q72 := @Eq.refl ℝ q3
                                              have q76 := Mist.nnonneg d
                                              have q85 := fun (q83 : Tropic.Good Mist.kit true true q58) => @Iff.mp (q59 < 1) _ (Tropic.Op.ltNot Mist.kit q9 q5) hp (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q5 q9) q83)
                                              have q87 := fun (q82 : Tropic.Good Mist.kit false false q5) => Mist.Rule.bridge_pn q5 q9 false q85 q64 (Tropic.Step.of_zero Mist.kit q5 true q82)
                                              have q91 := fun (q88 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) => have q89 := (Mist.Rule.log_z _ (@Iff.mp _ _ (@Tropic.Step.inv_good _ _ _ rfl _ _) q88) :);
                                                have q90 := (Tropic.Step.of_zero Mist.kit (Real.log (Mist.Rule.nat 2)) true q89 :); (Mist.Rule.log_pos_nat _ q90 :)
                                              have q92 := Tropic.Step.prod_nz Mist.kit q5 (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)) q6 (Tropic.Op.divRow Mist.kit q5 (Mist.Rule.nat 2)) q87 q91
                                              have q93 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q5 (Mist.Rule.nat 2)) q92
                                              have q94 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6)) true q93
                                              have q97 := Mist.Rule.eq_sign _ _ true (World.loss_inf s (Nat.cast d))
                                              have q99 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 M)) (Tropic.Op.leSub Mist.kit q10 M) hn
                                              have q106 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                           fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                           (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                           (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                           Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                           Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                           (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 16 (Tropic.Op.sub Mist.kit
                                                (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9)) 47 rfl rfl
                                              have q112 := @Iff.mp (2 ≤ M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Mist.Rule.nat 2) M)) (Tropic.Op.leSub Mist.kit (Mist.Rule.nat 2) M) hm
                                              have q113 := Mist.Rule.bridge_lr (Mist.Rule.nat 2) M false q112 (Mist.Rule.pos_nat 0)
                                              have q114 := Tropic.spot_intro Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d))
                                                                                           fun h => Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3
                                                                                           (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3)))
                                                                                           (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                           Real.log (Mist.Rule.nat 2)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                                                           Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                                           (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit
                                                (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9))
                                                (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) 19 (Tropic.Op.sub Mist.kit (Real.log
                                                (Mist.Rule.nat 2)) (Real.log M)) 47 rfl rfl
                                              have q124 := fun (q122 : Tropic.Good Mist.kit true true q6) => Tropic.Step.prod_nz Mist.kit q5 (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)) q6 (Tropic.Op.divRow Mist.kit q5
                                                (Mist.Rule.nat 2)) q87 q91 (Tropic.Step.sign_zero _ _ q70 q122)
                                              have q126 := fun (q1 : ¬Nat.cast d * ‖Q‖ ≤ 1 / 2) => have q56 := (fun (q54 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q6)) => have q55 := (@Iff.mpr (Nat.cast d * ‖Q‖ ≤ 1 / 2)
                                                (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q6)) (Tropic.Op.leSub Mist.kit q3 q6) q54 :); (q1 q55 :) :); have q74 := (fun (q53 : Tropic.Good Mist.kit false false
                                                (@Nat.cast Real Real.instNatCast d)) => have q71 := (Tropic.Step.of_zero ((Mist.kit : Tropic.Kit) :) (((Nat.cast d) : ℝ) :) ((true : Bool) :) q53 :); have q73 := (Tropic.Step.prod_sign
                                                ((Mist.kit : Tropic.Kit) :) (((Nat.cast d) : ℝ) :) ((‖Q‖ : ℝ) :) ((q3 : Mist.kit.K) :) q72 ((true : Bool) :) ((false : Bool) :) q71 q63 :); (Mist.Rule.bridge_pn q3 q6 false q56 q70 q73 :) :);
                                                have q79 := (fun (q75 : Tropic.Good Mist.kit false false ‖Q‖) => have q77 := (Tropic.Step.of_zero Mist.kit ‖Q‖ true q75 :); have q78 := (Tropic.Step.prod_sign ((Mist.kit : Tropic.Kit) :)
                                                (((Nat.cast d) : ℝ) :) ((‖Q‖ : ℝ) :) ((q3 : Mist.kit.K) :) q72 ((false : Bool) :) ((true : Bool) :) q76 q77 :); (Mist.Rule.bridge_pn q3 q6 false q56 q70 q78 :) :);
                                                have q80 := (Tropic.Step.prod_nz ((Mist.kit : Tropic.Kit) :) (((Nat.cast d) : ℝ) :) ((‖Q‖ : ℝ) :) ((q3 : Mist.kit.K) :) q72 q74 q79 :); have q81 := (Tropic.Step.of_zero Mist.kit
                                                (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) false (Mist.Rule.log_mul _ _ _ rfl q80) :); have q95 := (Tropic.Lin.plus _ _ _ _
                                                (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q11 q81) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 10))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q20 q94) :);
                                                have q103 := (fun (q96 : Tropic.Good Mist.kit false false q8) => have q98 := (@Iff.mp (Tropic.Good Mist.kit false false q8) (Tropic.Good Mist.kit false false M)
                                                (Tropic.Step.pow_zero_link Mist.kit M q8 1 rfl) q96 :); have q100 := (Mist.Rule.bridge_nn q10 M true q99 (Tropic.Step.of_zero Mist.kit M true q98) :); have q101 := (@Iff.mp
                                                (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true (@Nat.cast Real Real.instNatCast d)) q97 q100 :); have q102 := (Tropic.Step.prod_sign ((Mist.kit : Tropic.Kit) :)
                                                (((Nat.cast d) : ℝ) :) ((‖Q‖ : ℝ) :) ((q3 : Mist.kit.K) :) q72 ((true : Bool) :) ((false : Bool) :) q101 q63 :); (Mist.Rule.bridge_pn q3 q6 false q56 q70 q102 :) :);
                                                have q104 := (Tropic.Step.prod_nz Mist.kit ‖Q‖ q8 q9 rfl q79 q103 :); have q105 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8))
                                                (Real.log q9)) true (Mist.Rule.log_mul _ _ _ rfl q104) :); have q109 := (fun (q107 : Tropic.Good Mist.kit true true q9) => Tropic.Step.prod_nz Mist.kit ‖Q‖ q8 q9 rfl q79 q103
                                                (Tropic.Step.sign_zero _ _ q64 q107) :); have q110 := (Mist.Rule.bridge_l q5 q9 false (Classical.byContradiction q62) q109 :); have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 47 16))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q106 q105) (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Lin.ofGood _ _ true q7 false _ _ q36 q110) :); have q118 := (fun
                                                (q115 : Tropic.Good Mist.kit true true q10) => have q116 := (@Iff.mp (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true (@Nat.cast Real Real.instNatCast d)) q97 q115 :);
                                                have q117 := (Tropic.Step.prod_sign ((Mist.kit : Tropic.Kit) :) (((Nat.cast d) : ℝ) :) ((‖Q‖ : ℝ) :) ((q3 : Mist.kit.K) :) q72 ((true : Bool) :) ((false : Bool) :) q116 q63 :);
                                                (Mist.Rule.bridge_pn q3 q6 false q56 q70 q117 :) :); have q119 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q43 (Mist.Rule.bridge_lr q10 M false q99 q118) :);
                                                have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Lin.ofGood _ _ true q7 true _ _ q114 q113) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 47 20))) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q52 _ q95) _ (Tropic.Lin.plus _ _ _ _ _ q111 _ q120) :);
                                                (Tropic.Lin.finish Mist.kit ({ base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h =>
                                                                                 Real.log ‖Q‖) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Tropic.fork Mist.kit 3 (fun h =>
                                                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log ‖Q‖)) (Real.log q3)) fun h => Real.log q3))) (Tropic.fork Mist.kit 7
                                                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 6 (fun h => Real.log (Mist.Rule.nat 2)) fun h =>
                                                                                 Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log
                                                                                 (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit
                                                                                 (Mist.Rule.nat 2)))) (Real.log q6))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => q7)
                                                   (Tropic.fork Mist.kit 13 (fun h => Real.log q8) (Tropic.fork Mist.kit 14 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)))) (Tropic.fork Mist.kit 18
                                                   (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log ‖Q‖) (Real.log q8)) (Real.log q9)) (Tropic.fork Mist.kit 17 (fun h => Real.log q9) fun h =>
                                                   Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q9))) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log (Mist.Rule.nat 2)) (Real.log M)) (Tropic.fork Mist.kit 20 (fun h =>
                                                   Tropic.Op.sub Mist.kit (Real.log q10) (Real.log M)) fun h => Real.log q10)))) }) true q7 true (Tropic.Pack.spot (Nat.pow 47 12)) (@Tropic.spot_intro _ _ 12 _ 47 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.spot
                                                   (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3))
                                                   (Tropic.Pack.spot (Nat.pow 47 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.spot
                                                   (Nat.pow 47 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 8))
                                                   (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 10))
                                                   (Tropic.Pack.spot (Nat.pow 47 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 12))
                                                   (Tropic.Pack.spot (Nat.pow 47 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                   (Nat.pow 47 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 14)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 47 1)) (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 16))
                                                   (Tropic.Pack.spot (Nat.pow 47 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Pack.spot (Nat.pow 47 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 47 19)) (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 47 20)) (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 21)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 47 0)))))))) (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 10)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16))) (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20)))))) q121 0 (@Tropic.checked _ _ _ 47 rfl rfl) (Mist.Rule.bridge_s q3 q6 false q56 q124) :)
                                              exact Classical.byContradiction q126)))
    rw [eq]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := ‖DFunLike.coe (E.auto s) P‖
     let q3 : ℝ := Tropic.Op.mul Mist.kit (@Nat.cast Real Real.instNatCast d) q2
     let q4 := Real.log q3
     let q5 : ℝ := Tropic.Op.mul Mist.kit q3 M
     let q6 := Real.log q5
     let q7 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q6
     let q8 := DFunLike.coe (World.v (World.inf s)) (Nat.cast d)
     let q9 : ℝ := Tropic.Op.mul Mist.kit q8 M
     have q10 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                                 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Real.log M) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q4 (Real.log M)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit q4 (Real.log M)) q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 10 (fun h =>
       Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) fun h =>
       Real.log q9) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 0 (Real.log (Nat.cast d)) 33 rfl rfl
     have q11 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                                 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Real.log M) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q4 (Real.log M)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit q4 (Real.log M)) q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 10 (fun h =>
       Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) fun h =>
       Real.log q9) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 1 (Real.log q2) 33 rfl rfl
     have q12 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                                 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Real.log M) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q4 (Real.log M)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit q4 (Real.log M)) q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 10 (fun h =>
       Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) fun h =>
       Real.log q9) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 2 (Tropic.Op.add Mist.kit (Real.log (Nat.cast d))
       (Real.log q2)) 33 rfl rfl
     have q13 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2))
     have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q13)
     have q15 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                                 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Real.log M) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q4 (Real.log M)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit q4 (Real.log M)) q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 10 (fun h =>
       Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) fun h =>
       Real.log q9) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log (Nat.cast d)) (Real.log q2)) q4) 33 rfl rfl
     have q16 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                                 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Real.log M) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q4 (Real.log M)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit q4 (Real.log M)) q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 10 (fun h =>
       Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) fun h =>
       Real.log q9) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 4 q4 33 rfl rfl
     have q17 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4
     have q18 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q12 q17)
     have q19 := Tropic.Lin.radd _ _ _ _ q16 _ _ (@Tropic.spot_intro _ _ 5 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 33 rfl rfl) rfl
     have q20 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                                 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Real.log M) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q4 (Real.log M)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit q4 (Real.log M)) q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 10 (fun h =>
       Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) fun h =>
       Real.log q9) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 7 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4
       (Real.log M)) q6) 33 rfl rfl
     have q21 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                                 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Real.log M) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q4 (Real.log M)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit q4 (Real.log M)) q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 10 (fun h =>
       Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) fun h =>
       Real.log q9) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 8 q6 33 rfl rfl
     have q22 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                                 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Real.log M) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q4 (Real.log M)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit q4 (Real.log M)) q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 10 (fun h =>
       Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) fun h =>
       Real.log q9) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 6 (Tropic.Op.add Mist.kit q4 (Real.log M)) 33 rfl rfl
     have q23 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log M)) q6
     have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q22 q23)
     have q25 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                                 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Real.log M) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q4 (Real.log M)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit q4 (Real.log M)) q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 10 (fun h =>
       Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) fun h =>
       Real.log q9) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 9 q7 33 rfl rfl
     have q26 := Tropic.Lin.radd _ _ _ _ q25 _ _ q21 _ _ q11 (Tropic.Op.subRow Mist.kit (Real.log q2) q6)
     have q27 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                                 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Real.log M) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q4 (Real.log M)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit q4 (Real.log M)) q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 10 (fun h =>
       Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) fun h =>
       Real.log q9) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 10 (Real.log q8) 33 rfl rfl
     have q28 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                                 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Real.log M) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q4 (Real.log M)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit q4 (Real.log M)) q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 10 (fun h =>
       Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) fun h =>
       Real.log q9) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 5 (Real.log M) 33 rfl rfl
     have q29 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                                 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Real.log M) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q4 (Real.log M)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit q4 (Real.log M)) q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 10 (fun h =>
       Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) fun h =>
       Real.log q9) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 11 (Tropic.Op.add Mist.kit (Real.log q8)
       (Real.log M)) 33 rfl rfl
     have q30 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M))
     have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ (Tropic.Lin.radd _ _ _ _ q27 _ _ q28 _ _ q29 q30)
     have q32 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ _ _ _ q27 _ _ q10 (@Mist.Rule.eq_log q8 _ (@World.inf_nat s d)))
     have q33 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                                 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Real.log M) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q4 (Real.log M)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit q4 (Real.log M)) q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 10 (fun h =>
       Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) fun h =>
       Real.log q9) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 14 (Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Step.one Mist.kit)) (Real.log q9)) 33 rfl rfl
     have q34 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                                 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Real.log M) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q4 (Real.log M)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit q4 (Real.log M)) q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 10 (fun h =>
       Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) fun h =>
       Real.log q9) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 13 (Real.log q9) 33 rfl rfl
     have q35 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                                 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Real.log M) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q4 (Real.log M)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit q4 (Real.log M)) q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 10 (fun h =>
       Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) fun h =>
       Real.log q9) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 15 (Real.log (Tropic.Step.one Mist.kit)) 33 rfl rfl
     have q36 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)
     have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q33 _ _ q34 _ _ q35 q36) _ q32
     have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 12 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 13 _ 33 rfl rfl) _ _ q29 (@Tropic.Op.subRow _ _ _))) _ q37
     have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q24) _ (Tropic.Lin.rzPlus _ _ _ q31 _ q38)
     have q43 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q9
     have q44 := @Iff.mp (1 ≤ q8 * M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q9)) q43 hd
     have q46 := fun (q41 : ¬Tropic.Good Mist.kit true false M) => have q42 := (Tropic.Step.prod_sign Mist.kit q8 M q9 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ q41) :);
       have q45 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q9 true q44 q42 :); (Tropic.Step.pos_one _ q45 :)
     have q51 := fun (q40 : Tropic.Good Mist.kit false false (@Nat.cast Real Real.instNatCast d)) => have q47 := (Tropic.Step.of_zero (Mist.kit : Tropic.Kit) ((Nat.cast d) : ℝ) (true : Bool) q40 :); have q48 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true (@Nat.cast Real Real.instNatCast d)) (Mist.Rule.eq_sign _ _ true (World.inf_nat s d)) q47 :); have q49 := (Tropic.Step.prod_sign _ _ _ q9 (@Eq.refl ℝ q9) _ _ q48
       (Classical.byContradiction q46) :); have q50 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q9 true q44 q49 :); (Tropic.Step.pos_one _ q50 :)
     have q56 := @Mist.normNonneg Pt NormedAddCommGroup.toSeminormedAddCommGroup (DFunLike.coe (E.auto s) P)
     have q57 := @Iff.mp (Tropic.Good Mist.kit true false q8) (Tropic.Good Mist.kit true false (@Nat.cast Real Real.instNatCast d)) (Mist.Rule.eq_sign _ _ false (World.inf_nat s d)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q58 := @Eq.refl ℝ q3
     have q59 := Tropic.Step.prod_sign (Mist.kit : Tropic.Kit) ((Nat.cast d) : ℝ) (q2 : ℝ) (q3 : Mist.kit.K) q58 (false : Bool) (false : Bool) q57 q56
     have q60 := Tropic.Step.prod_sign _ _ _ _ rfl false _ q59 (Classical.byContradiction q46)
     have q68 := fun (q65 : Tropic.Good Mist.kit false false M) => have q66 := (Tropic.Step.prod_sign _ q8 _ q9 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit M true q65) :);
       have q67 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q9 true q44 q66 :); (Tropic.Step.pos_one _ q67 :)
     have q76 := fun (q73 : Tropic.Good Mist.kit false false q8) => have q74 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Tropic.Step.of_zero Mist.kit q8 true q73) (Classical.byContradiction q46) :); have q75 := (Mist.Rule.bridge_nn
       (Tropic.Step.one Mist.kit) q9 true q44 q74 :); (Tropic.Step.pos_one _ q75 :)
     have q77 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit q8 M q9 rfl q76 q68)
     have q78 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) false q77
     have q79 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                                 (fun h => Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Real.log M) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q4 (Real.log M)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit q4 (Real.log M)) q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 10 (fun h =>
       Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) fun h =>
       Real.log q9) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 12 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q8) (Real.log M)) (Real.log q9)) 33 rfl rfl
     have q80 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
     have q81 := Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) q9 false q44 (Tropic.Step.pos_one Mist.kit)
     have q82 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q35 q80) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Lin.ofGood _ _ true q7 true _ _ q33 q81)
     have q83 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q79 q78) _ q82
     have q88 := fun (q1 : ¬q2 ≤ Nat.cast d * ‖Q‖ * M) => have q55 := (fun (q53 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5)) => have q54 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5))
       (Tropic.Op.leSub Mist.kit q2 q5) q53 :); (q1 q54 :) :); have q62 := (fun (q52 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_pn q2 q5 false q55 q60 (Tropic.Step.of_zero Mist.kit q2 true q52) :);
       have q63 := (Tropic.Step.prod_nz (Mist.kit : Tropic.Kit) ((Nat.cast d) : ℝ) (q2 : ℝ) (q3 : Mist.kit.K) q58 q51 q62 :); have q64 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d))
       (Real.log q2)) q4) true (Mist.Rule.log_mul _ _ _ rfl q63) :); have q69 := (Tropic.Step.prod_nz Mist.kit q3 M q5 (@Eq.refl ℝ q5) q63 q68 :); have q70 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4
       (Real.log M)) q6) true (Mist.Rule.log_mul _ _ _ rfl q69) :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q15 q64) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 7))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q20 q70) :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q39) _ q71 :); have q86 := (fun (q84 : Tropic.Good Mist.kit true true q5) =>
       Tropic.Step.prod_nz Mist.kit q3 M q5 (@Eq.refl ℝ q5) q63 q68 (Tropic.Step.sign_zero _ _ q60 q84) :);
       (Tropic.Lin.finish Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Nat.cast d)) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                        Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Nat.cast d)) (Real.log q2)) q4)) (Tropic.fork Mist.kit 5
                                        (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Real.log M) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q4 (Real.log M)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4
                                        (Real.log M)) q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Tropic.Op.add Mist.kit
          (Real.log q8) (Real.log M))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log M)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 14
          (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) true q7 true (Tropic.Pack.spot (Nat.pow 33 9)) (@Tropic.spot_intro _ _ 9 _ 33 rfl rfl)
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 5)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 33 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))))
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 33 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))))
          (Tropic.Lin.plus _ _ _ _ _ q72 _ q83) 0 (@Tropic.checked _ _ _ 33 rfl rfl) (Mist.Rule.bridge_s q2 q5 false q55 q86) :)
     exact Classical.byContradiction q88)

namespace Disk

variable {D : Disk E w}

def Tiny (D : Disk E w) : Prop := D.r * E.slack w ^ 32 ≤ 1

lemma Tiny.lt (h : D.Tiny) (hp : P ∈ D) :
    E.rho w (P-D.center) * E.slack w ^ 32 < 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Model.rho E.toModel w (P - D.center)
   let q3 := Real.log q2
   let q4 : ℝ := Tropic.Op.pow Mist.kit (Geo.slack E w) 32
   let q5 : ℝ := Tropic.Op.mul Mist.kit q2 q4
   let q6 : ℝ := Tropic.Op.mul Mist.kit D.r q4
   let q7 : ℝ := Tropic.Op.sub Mist.kit (Real.log D.r) q3
   have q8 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit q3
                                              (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q4)) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h =>
                                              Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log (Tropic.Step.one Mist.kit))
     (Tropic.fork Mist.kit 7 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r)
     (Real.log q4)) (Real.log q6)) fun h => Real.log q6) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log (Tropic.Step.one Mist.kit))) fun h => q7))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3
     (Real.log q4)) (Real.log q5)) 27 rfl rfl
   have q9 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit q3
                                              (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q4)) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h =>
                                              Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log (Tropic.Step.one Mist.kit))
     (Tropic.fork Mist.kit 7 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r)
     (Real.log q4)) (Real.log q6)) fun h => Real.log q6) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log (Tropic.Step.one Mist.kit))) fun h => q7))) }) 4 (Real.log q5) 27 rfl rfl
   have q10 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit q3
                                               (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q4)) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log (Tropic.Step.one Mist.kit))
     (Tropic.fork Mist.kit 7 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r)
     (Real.log q4)) (Real.log q6)) fun h => Real.log q6) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log (Tropic.Step.one Mist.kit))) fun h => q7))) }) 2 (Tropic.Op.add Mist.kit q3 (Real.log q4)) 27 rfl rfl
   have q11 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q4)) (Real.log q5)
   have q12 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q11)
   have q13 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit q3
                                               (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q4)) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log (Tropic.Step.one Mist.kit))
     (Tropic.fork Mist.kit 7 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r)
     (Real.log q4)) (Real.log q6)) fun h => Real.log q6) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log (Tropic.Step.one Mist.kit))) fun h => q7))) }) 5 (Tropic.Op.sub Mist.kit (Real.log
     (Tropic.Step.one Mist.kit)) (Real.log q5)) 27 rfl rfl
   have q14 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit q3
                                               (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q4)) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log (Tropic.Step.one Mist.kit))
     (Tropic.fork Mist.kit 7 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r)
     (Real.log q4)) (Real.log q6)) fun h => Real.log q6) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log (Tropic.Step.one Mist.kit))) fun h => q7))) }) 6 (Real.log (Tropic.Step.one Mist.kit)) 27 rfl rfl
   have q15 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)
   have q16 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q9 _ _ q14 q15)
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl) rfl) _ q16
   have q18 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit q3
                                               (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q4)) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log (Tropic.Step.one Mist.kit))
     (Tropic.fork Mist.kit 7 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r)
     (Real.log q4)) (Real.log q6)) fun h => Real.log q6) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log (Tropic.Step.one Mist.kit))) fun h => q7))) }) 7 (Real.log D.r) 27 rfl rfl
   have q19 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit q3
                                               (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q4)) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log (Tropic.Step.one Mist.kit))
     (Tropic.fork Mist.kit 7 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r)
     (Real.log q4)) (Real.log q6)) fun h => Real.log q6) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log (Tropic.Step.one Mist.kit))) fun h => q7))) }) 1 (Real.log q4) 27 rfl rfl
   have q20 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit q3
                                               (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q4)) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log (Tropic.Step.one Mist.kit))
     (Tropic.fork Mist.kit 7 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r)
     (Real.log q4)) (Real.log q6)) fun h => Real.log q6) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log (Tropic.Step.one Mist.kit))) fun h => q7))) }) 8 (Tropic.Op.add Mist.kit (Real.log D.r)
     (Real.log q4)) 27 rfl rfl
   have q21 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q4))
   have q22 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 q21)
   have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 10 _ 27 rfl rfl) _ _ q20 (@Tropic.Op.subRow _ _ _)
   have q24 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit q3
                                               (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q4)) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log (Tropic.Step.one Mist.kit))
     (Tropic.fork Mist.kit 7 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r)
     (Real.log q4)) (Real.log q6)) fun h => Real.log q6) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log (Tropic.Step.one Mist.kit))) fun h => q7))) }) 11 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log
     (Tropic.Step.one Mist.kit))) 27 rfl rfl
   have q25 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit q3
                                               (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q4)) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log (Tropic.Step.one Mist.kit))
     (Tropic.fork Mist.kit 7 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r)
     (Real.log q4)) (Real.log q6)) fun h => Real.log q6) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log (Tropic.Step.one Mist.kit))) fun h => q7))) }) 10 (Real.log q6) 27 rfl rfl
   have q26 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log (Tropic.Step.one Mist.kit))
   have q27 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 12 q7 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 0 q3 27 rfl rfl) _ _ q18 (Tropic.Op.subRow Mist.kit (Real.log D.r) q3)
   have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q14 _ _ q25 q26) _ (Tropic.Lin.rzNeg _ _ _ q27)
   have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23) _ q28
   have q30 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q29)
   have q32 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q5
   have q34 := Tropic.Op.ltNot Mist.kit q5 (Tropic.Step.one Mist.kit)
   have q38 := Tropic.Step.pow_even Mist.kit (Geo.slack E w) q4 16 rfl
   have q43 := And.left (Model.rho_basic E.toModel w (P - D.center))
   have q54 := fun (q51 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit D.r q2)) => have q52 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit D.r q2)) (Tropic.Op.leSub Mist.kit D.r q2) q51 :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit q2 D.r) (Iff.mp (@mem_iff E w D P) hp) q52 :)
   have q56 := fun (q50 : Tropic.Good Mist.kit false false D.r) => Mist.Rule.bridge_pn D.r q2 false q54 q43 (Tropic.Step.of_zero Mist.kit D.r true q50)
   have q59 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit q3
                                               (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q4)) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h =>
                                               Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log (Tropic.Step.one Mist.kit))
     (Tropic.fork Mist.kit 7 (fun h => Real.log D.r) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r)
     (Real.log q4)) (Real.log q6)) fun h => Real.log q6) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log (Tropic.Step.one Mist.kit))) fun h => q7))) }) 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log D.r) (Real.log q4)) (Real.log q6)) 27 rfl rfl
   have q63 := fun (q61 : ¬Tropic.Good Mist.kit true false D.r) => Mist.Rule.bridge_pn D.r q2 false q54 q43 (Tropic.Step.sign_cover _ _ q61)
   have q64 := Tropic.Step.prod_sign Mist.kit D.r q4 q6 (@Eq.refl ℝ q6) false false (Classical.byContradiction q63) q38
   have q67 := Tropic.Op.leSub Mist.kit q6 (Tropic.Step.one Mist.kit)
   have q68 := @Iff.mp (D.r * Geo.slack E w ^ 32 ≤ 1 :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 (Tropic.Step.one Mist.kit))) q67 h
   have q78 := fun (q1 : (¬q2 * Geo.slack E w ^ 32 < 1 :)) => have q36 := (fun (q33 : ¬Tropic.Op.le Mist.kit (Tropic.Step.one Mist.kit) q5) => have q35 := (@Iff.mpr (q2 * Geo.slack E w ^ 32 < 1 :) _ q34 q33 :); (q1 q35 :) :);
     have q37 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q5)) q32 (Classical.byContradiction q36) :); have q41 := (fun (q31 : Tropic.Good Mist.kit false false q2) =>
     have q39 := (Tropic.Step.prod_sign Mist.kit q2 q4 q5 (@Eq.refl ℝ q5) true false (Tropic.Step.of_zero Mist.kit q2 true q31) q38 :); have q40 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q5 true q37 q39 :);
     (Tropic.Step.pos_one _ q40 :) :); have q46 := (fun (q42 : Tropic.Good Mist.kit false false q4) => have q44 := (Tropic.Step.prod_sign Mist.kit q2 q4 q5 (@Eq.refl ℝ q5) false true q43 (Tropic.Step.of_zero Mist.kit q4 true q42) :);
     have q45 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q5 true q37 q44 :); (Tropic.Step.pos_one _ q45 :) :); have q47 := (Tropic.Step.prod_nz Mist.kit q2 q4 q5 rfl q41 q46 :); have q48 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q4)) (Real.log q5)) false (Mist.Rule.log_mul _ _ _ rfl q47) :); have q49 := (Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.spot (Nat.pow 27 3))
     (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q8 q48) :); have q57 := (Tropic.Step.prod_nz Mist.kit D.r q4 q6 rfl q56 q46 :); have q58 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q4))
     (Real.log q6)) true (Mist.Rule.log_mul _ _ _ rfl q57) :); have q66 := (fun (q60 : Tropic.Good Mist.kit true true q6) => Tropic.Step.prod_nz Mist.kit D.r q4 q6 rfl q56 q46 (Tropic.Step.sign_zero _ _ q64 q60) :);
     have q69 := (Mist.Rule.bridge_lr q6 (Tropic.Step.one Mist.kit) false q68 q66 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q59 q58) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ true q7 true _ _ q24 q69) :); have q71 := (Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) q5 false q37 (Tropic.Step.pos_one Mist.kit) :); have q72 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Lin.ofGood _ _ true q7 true _ _ q13 q71) _ q70 :); have q76 := (fun (q73 : Tropic.Good Mist.kit true true q2) => have q74 := (Tropic.Step.prod_sign Mist.kit q2 q4 q5
     (@Eq.refl ℝ q5) true false q73 q38 :); have q75 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q5 true q37 q74 :); (Tropic.Step.pos_one _ q75 :) :);
     (Tropic.Lin.finish Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit q3 (Real.log q4)))
                                      (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q3 (Real.log q4)) (Real.log q5)) (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log
                                      (Tropic.Step.one Mist.kit)) (Real.log q5)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 7 (fun h => Real.log D.r) fun h =>
        Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q4)) (Real.log q6)) fun h => Real.log q6)
        (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log (Tropic.Step.one Mist.kit))) fun h => q7))) }) true q7 true (Tropic.Pack.spot (Nat.pow 27 12)) (@Tropic.spot_intro _ _ 12 _ 27 rfl rfl)
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))))))) (Tropic.Pack.spot (Nat.pow 27 3)))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))))
        (Tropic.Lin.plus _ _ _ _ _ q49 _ q72) 0 (@Tropic.checked _ _ _ 27 rfl rfl) (Mist.Rule.bridge_s D.r q2 false q54 q76) :)
   exact Classical.byContradiction q78)

lemma Tiny.half (h : D.Tiny) : D.half.Tiny := by
  rw [Tiny, half_r]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := World.loss w 2
   let q5 : ℝ := Tropic.Op.div Mist.kit D.r q3
   let q6 : ℝ := Tropic.Op.pow Mist.kit (Geo.slack E w) 32
   let q7 : ℝ := Tropic.Op.mul Mist.kit q5 q6
   let q8 : ℝ := Tropic.Step.one Mist.kit
   let q9 : ℝ := Tropic.Op.sub Mist.kit q7 q8
   have q15 := Tropic.Step.pow_even Mist.kit (Geo.slack E w) q6 16 rfl
   let q28 : ℝ := Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q8)
   let q29 : (Tropic.Basis Mist.kit) := { base := 9613492967, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.inv Mist.kit q3)) (Tropic.fork Mist.kit 1
                                            (fun h => Real.log q3) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 3 (fun h => Real.log D.r) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log
                                            (Tropic.Op.inv Mist.kit q3))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log (Tropic.Op.inv Mist.kit q3))) (Real.log q5)))) (Tropic.fork Mist.kit 8
                                            (Tropic.fork Mist.kit 6 (fun h => Real.log q5) (Tropic.fork Mist.kit 7 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q6))) (Tropic.fork Mist.kit 10
                                            (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q6)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 11 (fun h => q28) fun h =>
                                            Real.log q8)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q6)) (Tropic.fork Mist.kit 14 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q6)) (Real.log (Tropic.Op.mul Mist.kit D.r q6))) fun h => Real.log (Tropic.Op.mul Mist.kit D.r q6))) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Op.mul Mist.kit D.r q6)) (Real.log q8)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q8)) fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))))) (Tropic.fork Mist.kit 21
     (Tropic.fork Mist.kit 19 (fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 20 (fun h => Mist.Rule.scale 69314 q8) fun h => q8)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit
     (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q8)) fun h => Mist.Rule.scale 69315 q8) (Tropic.fork Mist.kit 24 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2)))
     (Mist.Rule.scale 69315 q8)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 2)))))) }
   have q30 := Tropic.spot_intro Mist.kit q29 0 (Real.log (Tropic.Op.inv Mist.kit q3)) 9613492967 rfl rfl
   have q31 := Tropic.spot_intro Mist.kit q29 1 (Real.log q3) 9613492967 rfl rfl
   have q32 := Tropic.spot_intro Mist.kit q29 2 (Tropic.Step.zero Mist.kit) 9613492967 rfl rfl
   have q33 := Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q32 (Mist.Rule.log_inv q3)
   have q34 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q33) 100000
   have q35 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.radd _ q29 _ _ (@Tropic.spot_intro _ q29 5 _ 9613492967 rfl rfl) _ _ (@Tropic.spot_intro _ q29 6 _ 9613492967 rfl rfl) _ _
     (@Tropic.spot_intro _ q29 4 _ 9613492967 rfl rfl) (@Tropic.Op.subRow _ _ _))) 100000
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q29 _ (@Tropic.Lin.radd _ q29 _ _ (@Tropic.spot_intro _ q29 3 _ 9613492967 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro _ q29 4 _ 9613492967 rfl rfl) rfl) 100000) _ q35
   have q37 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.radd _ q29 _ _ (@Tropic.spot_intro _ q29 9 _ 9613492967 rfl rfl) _ _ (@Tropic.spot_intro _ q29 10 _ 9613492967 rfl rfl) _ _
     (@Tropic.spot_intro _ q29 8 _ 9613492967 rfl rfl) (@Tropic.Op.subRow _ _ _))) 100000
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q29 _ (@Tropic.Lin.radd _ q29 _ _ (@Tropic.spot_intro _ q29 6 _ 9613492967 rfl rfl) _ _ (@Tropic.spot_intro _ q29 7 _ 9613492967 rfl rfl) _ _
     (@Tropic.spot_intro _ q29 8 _ 9613492967 rfl rfl) rfl) 100000) _ q37
   have q39 := Tropic.spot_intro Mist.kit q29 11 q28 9613492967 rfl rfl
   have q40 := Tropic.spot_intro Mist.kit q29 12 (Real.log q8) 9613492967 rfl rfl
   have q41 := Tropic.spot_intro Mist.kit q29 10 (Real.log q7) 9613492967 rfl rfl
   have q42 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q8)
   have q43 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q39 _ _ q40 _ _ q41 q42)
   have q44 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.radd _ q29 _ _ (@Tropic.spot_intro _ q29 3 _ 9613492967 rfl rfl) _ _ (@Tropic.spot_intro _ q29 7 _ 9613492967 rfl rfl) _ _
     (@Tropic.spot_intro _ q29 13 _ 9613492967 rfl rfl) rfl)) 100000
   have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q43 100000) _ q44
   have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q34 _ q36) _ (Tropic.Lin.rzPlus _ _ _ q38 _ q45)
   have q47 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ q29 _ _ (@Tropic.spot_intro _ q29 14 _ 9613492967 rfl rfl) _ _ (@Tropic.spot_intro _ q29 15 _ 9613492967 rfl rfl) _ _ (@Tropic.spot_intro _ q29 13 _ 9613492967 rfl rfl)
     (@Tropic.Op.subRow _ _ _)) 100000
   have q48 := Tropic.spot_intro Mist.kit q29 16 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.mul Mist.kit D.r q6)) (Real.log q8)) 9613492967 rfl rfl
   have q49 := Tropic.spot_intro Mist.kit q29 15 (Real.log (Tropic.Op.mul Mist.kit D.r q6)) 9613492967 rfl rfl
   have q50 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.mul Mist.kit D.r q6)) (Real.log q8)
   have q51 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q48 _ _ q40 _ _ q49 q50) 100000
   have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.rscale _ q29 _ _ (@Tropic.spot_intro _ q29 18 _ 9613492967 rfl rfl) _ _ (@Tropic.spot_intro _ q29 19 _ 9613492967 rfl rfl) 1 100000
     (@Mist.Rule.scale_row _ 100000))) _ (@Tropic.Lin.rzTimes _ q29 _ (@Tropic.Lin.rscale _ q29 _ _ (@Tropic.spot_intro _ q29 20 _ 9613492967 rfl rfl) q8 _ (@Tropic.spot_intro _ q29 21 q8 9613492967 rfl rfl) 1 69314
     (@Mist.Rule.scale_row q8 69314)) 69315)
   have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q47 _ q51) _ q52
   have q54 := Tropic.spot_intro Mist.kit q29 20 (Mist.Rule.scale 69314 q8) 9613492967 rfl rfl
   have q55 := Tropic.spot_intro Mist.kit q29 18 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 9613492967 rfl rfl
   have q56 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q8)
   have q57 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q29 22 _ 9613492967 rfl rfl) _ _ q54 _ _ q55 q56
   have q58 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q57) 69315
   have q59 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.rscale _ q29 _ _ (@Tropic.spot_intro _ q29 23 _ 9613492967 rfl rfl) q8 _ (@Tropic.spot_intro _ q29 21 q8 9613492967 rfl rfl) 1 69315
     (@Mist.Rule.scale_row q8 69315))) 69314
   have q60 := Tropic.spot_intro Mist.kit q29 19 (Real.log (Mist.Rule.nat 2)) 9613492967 rfl rfl
   have q61 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 2))
   have q62 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q29 25 _ 9613492967 rfl rfl) _ _ q60 _ _ q31 q61
   have q63 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q62) 100000
   have q64 := Tropic.spot_intro Mist.kit q29 23 (Mist.Rule.scale 69315 q8) 9613492967 rfl rfl
   have q65 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q8)
   have q66 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q29 24 _ 9613492967 rfl rfl) _ _ q64 _ _ q55 q65
   have q67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q66 69314) _ q63
   have q68 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q58 _ q59) _ q67
   have q69 := Tropic.Lin.rzPlus _ _ _ q46 _ (Tropic.Lin.rzPlus _ _ _ q53 _ q68)
   have q70 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q71 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 2))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q32 q70) 100000
   have q72 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q69) _ q71
   have q81 := Tropic.spot_intro Mist.kit q29 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q6)) (Real.log q7)) 9613492967 rfl rfl
   have q86 := Tropic.spot_intro Mist.kit q29 14 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q6)) (Real.log (Tropic.Op.mul Mist.kit D.r q6))) 9613492967 rfl rfl
   have q91 := Tropic.Op.leSub Mist.kit (Tropic.Op.mul Mist.kit D.r q6) q8
   have q92 := @Iff.mp (D.r * Geo.slack E w ^ 32 ≤ 1 :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Op.mul Mist.kit D.r q6) q8)) q91 h
   have q97 := fun (q95 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q8))) => Mist.Rule.log_two_lower (@Tropic.Step.sign_cover _ _ q95)
   have q98 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (@Tropic.spot_intro _ q29 22 _ 9613492967 rfl rfl) (Classical.byContradiction q97)
   have q99 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9613492967 22)) q98 69315
   have q100 := Tropic.Lin.ofGood _ _ true q28 true _ _ (@Tropic.spot_intro _ q29 24 _ 9613492967 rfl rfl) (@Tropic.Step.sign_cover _ _ Mist.Rule.log_two_upper)
   have q101 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 24))) q100 69314
   have q103 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q29 _ _ (@Tropic.spot_intro _ q29 6 _ 9613492967 rfl rfl) _ _ (@Tropic.spot_intro _ q29 7 _ 9613492967 rfl rfl) _ _ (@Tropic.spot_intro _ q29 8 _ 9613492967 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.radd _ q29 _ _ q81 _ _ q41 _ _ (@Tropic.spot_intro _ q29 8 _ 9613492967 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q104 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.radd _ q29 _ _ (@Tropic.spot_intro _ q29 5 _ 9613492967 rfl rfl) _ _ (@Tropic.spot_intro _ q29 6 _ 9613492967 rfl rfl) _ _
     (@Tropic.spot_intro _ q29 4 _ 9613492967 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q103
   have q105 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q29 _ (Tropic.Lin.rzNeg _ _ _ q33) _ (@Tropic.Lin.radd _ q29 _ _ (@Tropic.spot_intro _ q29 3 _ 9613492967 rfl rfl) _ _ q30 _ _
     (@Tropic.spot_intro _ q29 4 _ 9613492967 rfl rfl) rfl)) _ q104
   have q106 := Tropic.Lin.rzPlus _ _ _ q43 _ (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.radd _ q29 _ _ (@Tropic.spot_intro _ q29 3 _ 9613492967 rfl rfl) _ _ (@Tropic.spot_intro _ q29 7 _ 9613492967 rfl rfl) _ _
     (@Tropic.spot_intro _ q29 13 _ 9613492967 rfl rfl) rfl))
   have q107 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q8)
   have q108 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q29 17 _ 9613492967 rfl rfl) _ _ q40 _ _ q31 q107
   have q109 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q48 _ _ q40 _ _ q49 q50) _ (Tropic.Lin.rzNeg _ _ _ q108)
   have q110 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q29 _ _ q86 _ _ q49 _ _ (@Tropic.spot_intro _ q29 13 _ 9613492967 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q109
   have q111 := Tropic.Lin.rzPlus _ _ _ q105 _ (Tropic.Lin.rzPlus _ _ _ q106 _ q110)
   have q112 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q111) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 2))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q32 q70)
   have q114 := Tropic.Step.of_zero Mist.kit (Real.log q8) false Real.log_one
   have q140 := Tropic.Step.inv_good Mist.kit q3 (Tropic.Op.inv Mist.kit q3) rfl true false
   have q145 := fun (q143 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q143)
   have q155 := fun (q153 : ¬Tropic.Good Mist.kit true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q153)
   have q160 := fun (q1 : (¬D.r / q3 * Geo.slack E w ^ 32 ≤ 1 :)) => have q11 := (fun (q4 : ¬Tropic.Good Mist.kit true false q9) => have q10 := (@Iff.mpr (D.r / q3 * Geo.slack E w ^ 32 ≤ 1 :) (Tropic.Good Mist.kit true true q9)
     (Tropic.Op.leSub Mist.kit q7 q8) (Tropic.Step.sign_cover _ _ q4) :); (q1 q10 :) :); have q18 := (fun (q13 : Tropic.Good Mist.kit false false D.r) => have q14 := (Tropic.Step.prod_left Mist.kit D.r (Tropic.Op.inv Mist.kit q3) q5
     (Tropic.Op.divRow Mist.kit D.r q3) q13 :); have q16 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero Mist.kit q5 true q14) q15 :); (Mist.Rule.bridge_np q7 q8 false (Classical.byContradiction q11)
     (Tropic.Step.pos_one Mist.kit) q16 :) :); have q23 := (fun (q20 : ¬Tropic.Good Mist.kit true false q5) => have q21 := (Tropic.Step.prod_sign _ _ _ _ rfl true false (Tropic.Step.sign_cover _ _ q20) q15 :);
     (Mist.Rule.bridge_np q7 q8 false (Classical.byContradiction q11) (Tropic.Step.pos_one Mist.kit) q21 :) :); have q26 := (fun (q19 : Tropic.Good Mist.kit false false q6) => have q24 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _
     (Classical.byContradiction q23) (Tropic.Step.of_zero Mist.kit q6 true q19) :); (Mist.Rule.bridge_np q7 q8 false (Classical.byContradiction q11) (Tropic.Step.pos_one Mist.kit) q24 :) :); have q76 := (fun
     (q73 : Tropic.Good Mist.kit false false q5) => have q74 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero Mist.kit q5 true q73) q15 :); (Mist.Rule.bridge_np q7 q8 false (Classical.byContradiction q11)
     (Tropic.Step.pos_one Mist.kit) q74 :) :); have q77 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit D.r q3) q76 :); have q78 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r)
     (Real.log (Tropic.Op.inv Mist.kit q3))) (Real.log q5)) false q77 :); have q79 := (Tropic.Lin.ofGood _ _ _ q28 _ _ _ (@Tropic.spot_intro _ q29 5 _ 9613492967 rfl rfl) q78 :); have q80 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 9613492967 5)) q79 100000 :); have q82 := (Tropic.Step.prod_nz Mist.kit q5 q6 q7 (@Eq.refl ℝ q7) q76 q26 :); have q83 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5)
     (Real.log q6)) (Real.log q7)) false (Mist.Rule.log_mul _ _ _ rfl q82) :); have q84 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9613492967 9)) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q81 q83) 100000 :);
     have q85 := (Tropic.Lin.plus _ _ _ _ _ q72 _ (Tropic.Lin.plus _ _ _ _ _ q80 _ q84) :); have q87 := (Tropic.Step.prod_nz Mist.kit D.r q6 (Tropic.Op.mul Mist.kit D.r q6) rfl q18 q26 :); have q88 := (Mist.Rule.log_mul _ _ _ (@Eq.refl ℝ
     (Tropic.Op.mul Mist.kit D.r q6)) q87 :); have q89 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q6)) (Real.log (Tropic.Op.mul Mist.kit D.r q6))) true q88 :);
     have q90 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 14))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q86 q89) 100000 :); have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 9613492967 5)) q79 (Tropic.Pack.spot (Nat.pow 9613492967 9)) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q81 q83) :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9613492967 12))
     (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q40 q114) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 14))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q86 q89) :); have q124 := (fun (q122 : Tropic.Good Mist.kit true true q9) => q1 (@Iff.mpr _ _
     (Tropic.Op.leSub Mist.kit q7 q8) q122) :); have q125 := (Mist.Rule.bridge_s q7 q8 false q124 (Tropic.Step.pos_one Mist.kit) :); have q135 := (fun (q27 : ¬Tropic.Good Mist.kit true true (Tropic.Op.mul Mist.kit D.r q6)) =>
     have q93 := (Mist.Rule.bridge_lr (Tropic.Op.mul Mist.kit D.r q6) q8 false q92 q27 :); have q94 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 16)))
     (Tropic.Lin.ofGood _ _ true q28 true _ _ q48 q93) 100000 :); have q127 := (fun (q102 : ¬(q3 = 2 ∧ ¬Mist.Ultra (World.v w))) => have q116 := (And.left (@Tropic.Op.orElim _ _ (@World.loss_cases w _) q102) :); have q117 := (@Iff.mp
     (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 q8)) (Tropic.Op.eqSub Mist.kit q3 q8) q116 :); have q118 := (Mist.Rule.bridge_l q3 q8 false (Tropic.Step.of_zero _ _ false q117) (Tropic.Step.pos_one Mist.kit) :);
     have q119 := (Tropic.Lin.ofGood _ _ true q28 false _ _ (@Tropic.spot_intro _ q29 17 _ 9613492967 rfl rfl) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 16)))
     (Tropic.Lin.ofGood _ _ true q28 true _ _ q48 q93) (Tropic.Pack.spot (Nat.pow 9613492967 17)) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q112 _ q113) _ (Tropic.Lin.plus _ _ _ _ _ q115 _ q120) :);
     (Tropic.Lin.finish Mist.kit q29 true q28 true (Tropic.Pack.spot (Nat.pow 9613492967 11)) q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 0)) (Tropic.Pack.spot (Nat.pow 9613492967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9613492967 3)) (Tropic.Pack.spot (Nat.pow 9613492967 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9613492967 5)) (Tropic.Pack.spot (Nat.pow 9613492967 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9613492967 6)) (Tropic.Pack.spot (Nat.pow 9613492967 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 9))
     (Tropic.Pack.spot (Nat.pow 9613492967 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9613492967 11)) (Tropic.Pack.spot (Nat.pow 9613492967 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 3))
     (Tropic.Pack.spot (Nat.pow 9613492967 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 14)) (Tropic.Pack.spot
     (Nat.pow 9613492967 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 16)) (Tropic.Pack.spot (Nat.pow 9613492967 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 17)) (Tropic.Pack.spot (Nat.pow 9613492967 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9613492967 1))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 5)) (Tropic.Pack.spot (Nat.pow 9613492967 9)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 16))) (Tropic.Pack.spot
     (Nat.pow 9613492967 17))))) q121 0 (@Tropic.checked _ q29 _ 9613492967 rfl rfl) q125 :) :); have q128 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3
     (Mist.Rule.nat 2)) (And.left (Classical.byContradiction q127)) :); have q129 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 2))) false (Mist.Rule.bridge_eq _ _ q128) :);
     have q130 := (Tropic.Lin.ofGood _ _ _ q28 _ _ _ (@Tropic.spot_intro _ q29 25 _ 9613492967 rfl rfl) q129 :); have q131 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9613492967 25)) q130 100000 :);
     have q132 := (Tropic.Lin.plus _ _ _ _ _ q99 _ (Tropic.Lin.plus _ _ _ _ _ q101 _ q131) :); have q133 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q90 _ q94) _ q132 :); (Tropic.Lin.finish Mist.kit q29 true q28 true
     (Tropic.Pack.spot (Nat.pow 9613492967 11)) (@Tropic.spot_intro _ _ 11 _ 9613492967 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 0)) (Tropic.Pack.spot (Nat.pow 9613492967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 2))))) 100000) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 3)) (Tropic.Pack.spot (Nat.pow 9613492967 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 4)))) 100000) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 5)) (Tropic.Pack.spot (Nat.pow 9613492967 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 4))))) 100000))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 6)) (Tropic.Pack.spot (Nat.pow 9613492967 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 8)))) 100000)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 9)) (Tropic.Pack.spot (Nat.pow 9613492967 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 8))))) 100000))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 11)) (Tropic.Pack.spot (Nat.pow 9613492967 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9613492967 10))))) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 3)) (Tropic.Pack.spot (Nat.pow 9613492967 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9613492967 13))))) 100000)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 14)) (Tropic.Pack.spot (Nat.pow 9613492967 15)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 13)))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 16)) (Tropic.Pack.spot (Nat.pow 9613492967 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9613492967 15)))) 100000)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9613492967 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 9613492967 19)) 100000)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9613492967 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9613492967 21)) 69314))) 69315)))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 22)) (Tropic.Pack.spot (Nat.pow 9613492967 20))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9613492967 18))))) 69315) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9613492967 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 9613492967 21)) 69315)))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 24)) (Tropic.Pack.spot (Nat.pow 9613492967 23))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9613492967 18)))) 69314) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9613492967 25)) (Tropic.Pack.spot (Nat.pow 9613492967 19))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9613492967 1))))) 100000))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 2))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9613492967 5)) 100000)
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9613492967 9)) 100000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9613492967 14))) 100000) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9613492967 16))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9613492967 22)) 69315) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9613492967 24))) 69314) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9613492967 25)) 100000))))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q133) 99999 (@Tropic.checked _ q29 _ 9613492967 rfl rfl) q125 :) :); have q139 := (fun
     (q12 : Tropic.Good Mist.kit true false D.r) => have q136 := (Tropic.Step.prod_sign Mist.kit D.r q6 (Tropic.Op.mul Mist.kit D.r q6) (@Eq.refl ℝ (Tropic.Op.mul Mist.kit D.r q6)) false false q12 q15 :);
     have q137 := (Tropic.Step.sign_zero _ _ q136 (Classical.byContradiction q135) :); (Tropic.Step.prod_nz Mist.kit D.r q6 (Tropic.Op.mul Mist.kit D.r q6) (@Eq.refl ℝ (Tropic.Op.mul Mist.kit D.r q6)) q18 q26 q137 :) :); have q150 := (fun
     (q141 : q3 = 2 ∧ ¬Mist.Ultra (World.v w)) => have q142 := (Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (@And.left _ _ q141)) :); have q146 := (Mist.Rule.bridge_nn q3
     (Mist.Rule.nat 2) false q142 (Classical.byContradiction q145) :); have q147 := (Tropic.Step.prod_sign _ D.r _ q5 (Tropic.Op.divRow Mist.kit D.r q3) true _ (Tropic.Step.sign_cover _ _ q139) (Iff.mpr q140 q146) :);
     have q148 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q147 q15 :); (Mist.Rule.bridge_np q7 q8 false (Classical.byContradiction q11) (Tropic.Step.pos_one Mist.kit) q148 :) :); have q151 := (And.left (Tropic.Op.orElim _ _
     (World.loss_cases w 2) q150) :); have q152 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 q8)) (Tropic.Op.eqSub Mist.kit q3 q8) q151 :); have q156 := (Mist.Rule.bridge_nn q3 q8 false
     (Tropic.Step.of_zero _ _ false q152) (Classical.byContradiction q155) :); have q157 := (Tropic.Step.prod_sign _ D.r _ q5 (Tropic.Op.divRow Mist.kit D.r q3) true _ (Tropic.Step.sign_cover _ _ q139) (Iff.mpr q140 q156) :);
     have q158 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q157 q15 :); (Mist.Rule.bridge_np q7 q8 false (Classical.byContradiction q11) (Tropic.Step.pos_one Mist.kit) q158 :)
   exact Classical.byContradiction q160)

lemma Tiny.recenter (h : D.Tiny) (P) : (D.recenter P).Tiny := h

lemma Tiny.param (h : D.Tiny) : D.Holds (FF.param E D.center) (D.r * E.slack w ^ 12) :=
  ⟨fun hp => (param_local (h.lt hp)).1, fun hp =>
    (param_local (h.lt hp)).2.1.trans (by (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1
                                           let q2 := Model.rho E.toModel w (qi1 - D.center)
                                           let q3 : ℝ := Tropic.Op.pow Mist.kit (Geo.slack E w) 12
                                           let q4 : ℝ := Tropic.Op.mul Mist.kit q2 q3
                                           let q5 := Real.log q4
                                           let q6 : ℝ := Tropic.Op.mul Mist.kit D.r q3
                                           let q7 := Real.log q6
                                           let q8 : ℝ := Tropic.Op.sub Mist.kit q5 q7
                                           have q9 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3)
                                                                                      (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit
                                                                                      (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r)
                                             (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) q7))
                                             (Tropic.fork Mist.kit 8 (fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q2)))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                             (Real.log q2) (Real.log q3)) q5) 23 rfl rfl
                                           have q10 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3)
                                                                                       (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit
                                                                                       (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r)
                                             (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) q7))
                                             (Tropic.fork Mist.kit 8 (fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q2)))) }) 4 q5 23 rfl rfl
                                           have q11 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3)
                                                                                       (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit
                                                                                       (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r)
                                             (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) q7))
                                             (Tropic.fork Mist.kit 8 (fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q2)))) }) 2 (Tropic.Op.add Mist.kit (Real.log q2)
                                             (Real.log q3)) 23 rfl rfl
                                           have q12 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5
                                           have q13 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 q12)
                                           have q14 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3)
                                                                                       (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit
                                                                                       (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r)
                                             (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) q7))
                                             (Tropic.fork Mist.kit 8 (fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q2)))) }) 5 (Real.log D.r) 23 rfl rfl
                                           have q15 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3)
                                                                                       (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit
                                                                                       (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r)
                                             (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) q7))
                                             (Tropic.fork Mist.kit 8 (fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q2)))) }) 1 (Real.log q3) 23 rfl rfl
                                           have q16 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3)
                                                                                       (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit
                                                                                       (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r)
                                             (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) q7))
                                             (Tropic.fork Mist.kit 8 (fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q2)))) }) 6 (Tropic.Op.add Mist.kit (Real.log D.r)
                                             (Real.log q3)) 23 rfl rfl
                                           have q17 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3))
                                           have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q17)
                                           have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) rfl) _
                                             (Tropic.Lin.rzPlus _ _ _ q13 _ q18)
                                           have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 q8 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 8 q7 23 rfl rfl) _ _ q10 (Tropic.Op.subRow Mist.kit q5 q7)
                                           have q21 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3)
                                                                                       (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit
                                                                                       (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r)
                                             (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) q7))
                                             (Tropic.fork Mist.kit 8 (fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q2)))) }) 10 (Tropic.Op.sub Mist.kit (Real.log D.r)
                                             (Real.log q2)) 23 rfl rfl
                                           have q22 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3)
                                                                                       (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit
                                                                                       (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r)
                                             (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) q7))
                                             (Tropic.fork Mist.kit 8 (fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q2)))) }) 0 (Real.log q2) 23 rfl rfl
                                           have q23 := Tropic.Op.subRow Mist.kit (Real.log D.r) (Real.log q2)
                                           have q24 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ q14 q23)
                                           have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q24
                                           have q26 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3)
                                                                                       (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit
                                                                                       (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r)
                                             (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) q7))
                                             (Tropic.fork Mist.kit 8 (fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q2)))) }) 7 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                             (Real.log D.r) (Real.log q3)) q7) 23 rfl rfl
                                           have q27 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3)
                                                                                       (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit
                                                                                       (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r)
                                             (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) q7))
                                             (Tropic.fork Mist.kit 8 (fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.sub Mist.kit (Real.log D.r) (Real.log q2)))) }) 8 q7 23 rfl rfl
                                           have q28 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) q7
                                           have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q26 _ _ q27 _ _ q16 q28) _ q25
                                           have q30 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q29)
                                           let q37 : ℝ := Tropic.Op.sub Mist.kit D.r q2
                                           have q40 := fun (q36 : Tropic.Good Mist.kit true true q37) => have q38 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q37) (Tropic.Op.leSub Mist.kit D.r q2) q36 :);
                                             (Iff.mp (Tropic.Op.ltNot Mist.kit q2 D.r) (Iff.mp (@mem_iff E w D qi1) hp) q38 :)
                                           have q42 := fun (q35 : ¬Tropic.Good Mist.kit true false D.r) => Mist.Rule.bridge_pn D.r q2 false q40 (@And.left _ _ (@Model.rho_basic _ w _)) (Tropic.Step.sign_cover _ _ q35)
                                           have q43 := Tropic.Step.pow_even Mist.kit (Geo.slack E w) q3 6 rfl
                                           have q44 := Tropic.Step.prod_sign Mist.kit D.r q3 q6 (@Eq.refl ℝ q6) false false (Classical.byContradiction q42) q43
                                           have q48 := And.left (Model.rho_basic E.toModel w (qi1 - D.center))
                                           have q56 := fun (q54 : Tropic.Good Mist.kit false false D.r) => Mist.Rule.bridge_pn D.r q2 false q40 q48 (Tropic.Step.of_zero Mist.kit D.r true q54)
                                           have q62 := fun (q59 : ¬Tropic.Good Mist.kit true false q37) => have q60 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q37) (Tropic.Op.leSub Mist.kit D.r q2) (Tropic.Step.sign_cover _ _ q59) :);
                                             (Iff.mp (Tropic.Op.ltNot Mist.kit q2 D.r) (Iff.mp (@mem_iff E w D qi1) hp) q60 :)
                                           have q72 := fun (q1 : (¬q2 * Geo.slack E w ^ 12 ≤ D.r * Geo.slack E w ^ 12 :)) => have q34 := (fun (q32 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q6)) => have q33 := (@Iff.mpr _
                                             (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q6)) (Tropic.Op.leSub Mist.kit q4 q6) q32 :); (q1 q33 :) :); have q46 := (fun (q31 : Tropic.Good Mist.kit false false q2) =>
                                             have q45 := (Tropic.Step.prod_sign Mist.kit q2 q3 q4 (@Eq.refl ℝ q4) true false (Tropic.Step.of_zero Mist.kit q2 true q31) q43 :); (Mist.Rule.bridge_pn q4 q6 false q34 q44 q45 :) :);
                                             have q50 := (fun (q47 : Tropic.Good Mist.kit false false q3) => have q49 := (Tropic.Step.prod_sign Mist.kit q2 q3 q4 (@Eq.refl ℝ q4) false true q48 (Tropic.Step.of_zero Mist.kit q3 true q47) :);
                                             (Mist.Rule.bridge_pn q4 q6 false q34 q44 q49 :) :); have q51 := (Tropic.Step.prod_nz Mist.kit q2 q3 q4 rfl q46 q50 :); have q52 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
                                             (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) false (Mist.Rule.log_mul _ _ _ rfl q51) :); have q53 := (Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.spot (Nat.pow 23 3))
                                             (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q9 q52) :); have q57 := (Tropic.Step.prod_nz Mist.kit D.r q3 q6 rfl q56 q50 :); have q58 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
                                             (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) q7) true (Mist.Rule.log_mul _ _ _ rfl q57) :); have q65 := (fun (q63 : Tropic.Good Mist.kit true true q2) =>
                                             have q64 := (Tropic.Step.prod_sign Mist.kit q2 q3 q4 (@Eq.refl ℝ q4) true false q63 q43 :); (Mist.Rule.bridge_pn q4 q6 false q34 q44 q64 :) :); have q66 := (Mist.Rule.bridge_l D.r q2 false
                                             (Classical.byContradiction q62) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q26 q58) (Tropic.Pack.spot
                                             (Nat.pow 23 10)) (Tropic.Lin.ofGood _ _ true q8 false _ _ q21 q66) :); have q70 := (fun (q68 : Tropic.Good Mist.kit true true q6) => Tropic.Step.prod_nz Mist.kit D.r q3 q6 rfl q56 q50
                                             (Tropic.Step.sign_zero _ _ q44 q68) :); (Tropic.Lin.finish Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h =>
                                                                                                                      Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) (Tropic.fork Mist.kit 3
                                                                                                                      (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5) fun h => q5)))
                                                                                                                      (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log D.r) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                        Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)) q7))
                                                                                        (Tropic.fork Mist.kit 8 (fun h => q7) (Tropic.fork Mist.kit 9 (fun h => q8) fun h => Tropic.Op.sub Mist.kit (Real.log D.r)
                                                                                        (Real.log q2)))) }) true q8 true (Tropic.Pack.spot (Nat.pow 23 9)) (@Tropic.spot_intro _ _ 9 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                        (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))))
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
                                                                                        (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))))) (Tropic.Pack.spot
                                                                                        (Nat.pow 23 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.spot (Nat.pow 23 10))))
                                                                                        (Tropic.Lin.plus _ _ _ _ _ q53 _ q67) 0 (@Tropic.checked _ _ _ 23 rfl rfl) (Mist.Rule.bridge_s q4 q6 false q34 q70) :)
                                           exact Classical.byContradiction q72))⟩

end Disk

end OAI.NumberTheory.ShaFiniteness.Jets
