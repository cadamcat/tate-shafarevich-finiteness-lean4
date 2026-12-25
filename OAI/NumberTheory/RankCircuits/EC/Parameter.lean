-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.EC.Disk

/-!
# Local parameter and torsion separation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Model

private lemma param_key {a b : ℤ} {x y u v X Y m t : ℂ}
    (h : Chord a x y u v X Y m) (hxy : On a b x y) (ht : t = y-m*x) :
    -(x*v*Y + u*y*Y - X*y*v) = 2*a*m*t - 3*b*m^2 := by
  have dy : y = m*x + t := by rw [ht]; ring
  have dv : v = m*u + t := by linear_combination h.slope - ht
  have dY : Y = -(m*X + t) := by linear_combination h.last + ht
  have prod := h.prod hxy
  have pair := h.pair
  rw [←ht] at prod pair
  rw [dy,dv,dY]
  linear_combination 3*m^2*prod + 2*m*t*pair + t^2*h.sum

set_option maxHeartbeats 4000000 in
private lemma param_bound {a b : ℤ} {x y u v X Y m : ℂ}
    (h : Chord a x y u v X Y m) (hxy : On a b x y)
    (V : AbsoluteValue ℂ ℝ) [Mist.Ultra V] (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1)
    (hx : 1 ≤ r^2 * V x) (hu : 1 ≤ r^2 * V u) (hX : 1 ≤ r^2 * V X)
    (hy : V y ^2 = V x^3) (hv : V v ^2 = V u^3) (hY : V Y ^2 = V X^3) :
    V (x/y + u/v - X/Y) ≤ r^5 := by
  obtain ⟨ny,nv,nY⟩ : y ≠ 0 ∧ v ≠ 0 ∧ Y ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := Tropic.Step.pow_even Mist.kit r (Tropic.Op.pow Mist.kit r 2) 1 rfl
                                                   have q3 := Tropic.Step.pow_odd Mist.kit (DFunLike.coe V X) (Tropic.Op.pow Mist.kit (DFunLike.coe V X) 3) 1 rfl true
                                                   let q4 := Tropic.Op.pow Mist.kit (DFunLike.coe V Y) 2
                                                   have q5 := Tropic.Step.pow_zero_link Mist.kit (DFunLike.coe V Y) q4 1 rfl
                                                   have q8 := Tropic.Step.pow_odd Mist.kit (DFunLike.coe V x) (Tropic.Op.pow Mist.kit (DFunLike.coe V x) 3) 1 rfl true
                                                   let q9 := Tropic.Op.pow Mist.kit (DFunLike.coe V y) 2
                                                   have q10 := Tropic.Step.pow_zero_link Mist.kit (DFunLike.coe V y) q9 1 rfl
                                                   have q16 := fun (q7 : y = 0) => have q11 := (Iff.mpr (@And.right _ _ (@Mist.Abs.basic _ _ V y)) q7 :); have q12 := (@Iff.mpr (Tropic.Good Mist.kit false false q9)
                                                     (Tropic.Good Mist.kit false false (DFunLike.coe V y)) q10 q11 :); have q13 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true (Tropic.Op.pow Mist.kit
                                                     (DFunLike.coe V x) 3)) (Mist.Rule.eq_sign _ _ true hy) (Tropic.Step.of_zero _ _ true q12) :); have q14 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q2 (Iff.mp q8 q13) :);
                                                     have q15 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit r 2) (DFunLike.coe V x)) true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) hx) q14 :);
                                                     (Tropic.Step.pos_one _ q15 :)
                                                   have q18 := Tropic.Step.pow_odd Mist.kit (DFunLike.coe V u) (Tropic.Op.pow Mist.kit (DFunLike.coe V u) 3) 1 rfl true
                                                   let q19 := Tropic.Op.pow Mist.kit (DFunLike.coe V v) 2
                                                   have q20 := Tropic.Step.pow_zero_link Mist.kit (DFunLike.coe V v) q19 1 rfl
                                                   have q26 := fun (q17 : v = 0) => have q21 := (Iff.mpr (@And.right _ _ (@Mist.Abs.basic _ _ V v)) q17 :); have q22 := (@Iff.mpr (Tropic.Good Mist.kit false false q19)
                                                     (Tropic.Good Mist.kit false false (DFunLike.coe V v)) q20 q21 :); have q23 := (@Iff.mp (Tropic.Good Mist.kit true true q19) (Tropic.Good Mist.kit true true (Tropic.Op.pow Mist.kit
                                                     (DFunLike.coe V u) 3)) (Mist.Rule.eq_sign _ _ true hv) (Tropic.Step.of_zero _ _ true q22) :); have q24 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q2 (Iff.mp q18 q23) :);
                                                     have q25 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit r 2) (DFunLike.coe V u)) true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) hu) q24 :);
                                                     (Tropic.Step.pos_one _ q25 :)
                                                   have q35 := fun (q1 : ¬(y ≠ 0 ∧ v ≠ 0 ∧ Y ≠ 0)) => have q29 := (fun (q6 : ¬Y = 0) => have q27 := (And.intro (Iff.mpr (Iff.refl (¬v = 0)) q26) (Iff.mpr (Iff.refl (¬Y = 0)) q6) :); (q1
                                                     (And.intro (Iff.mpr (Iff.refl (¬y = 0)) q16) q27) :) :); have q30 := (Iff.mpr (@And.right _ _ (@Mist.Abs.basic _ _ V Y)) (Classical.byContradiction q29) :); have q31 := (@Iff.mpr
                                                     (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false (DFunLike.coe V Y)) q5 q30 :); have q32 := (@Iff.mp (Tropic.Good Mist.kit true true q4)
                                                     (Tropic.Good Mist.kit true true (Tropic.Op.pow Mist.kit (DFunLike.coe V X) 3)) (Mist.Rule.eq_sign _ _ true hY) (Tropic.Step.of_zero _ _ true q31) :);
                                                     have q33 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q2 (Iff.mp q3 q32) :); have q34 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) (Tropic.Op.mul Mist.kit
                                                     (Tropic.Op.pow Mist.kit r 2) (DFunLike.coe V X)) true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) hX) q33 :); (Tropic.Step.pos_one _ q34 :)
                                                   exact Classical.byContradiction q35)
  obtain ⟨t,ht⟩ : ∃ t, t = y-m*x := ⟨_,rfl⟩
  rw [show x/y + u/v - X/Y = -(2*a*m*t - 3*b*m^2)/(y*v*Y) by
    rw [←param_key h hxy ht]
    field_simp]
  have prod := h.prod hxy
  rw [←ht] at prod
  obtain ⟨p,q⟩ : V (y*v*Y) = V t^3 ∧ V t^2 = V x*V u*V X := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := DFunLike.coe V (y * v * Y)
     let q3 := DFunLike.coe V t
     let q4 := DFunLike.coe V x
     let q5 := DFunLike.coe V u
     let q6 := DFunLike.coe V X
     let q7 := Tropic.Op.pow Mist.kit q3 3
     let q8 := Real.log q7
     let q9 := Real.log q2
     let q10 := Tropic.Op.sub Mist.kit q9 q8
     let q11 := Tropic.Op.pow Mist.kit q3 2
     let q12 := Real.log q11
     let q13 := Tropic.Op.mul Mist.kit q4 q5
     let q14 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q13)
     let q15 := Tropic.Op.add Mist.kit (Real.log q13) (Real.log q6)
     let q16 := Tropic.Op.mul Mist.kit q13 q6
     let q17 := Real.log q16
     let q18 := Tropic.Op.sub Mist.kit q15 q17
     let q19 := Tropic.Op.sub Mist.kit q12 q17
     let q20 := DFunLike.coe V y
     let q21 := Tropic.Op.pow Mist.kit q20 2
     let q22 := Tropic.Op.pow Mist.kit q4 3
     let q23 := DFunLike.coe V v
     let q24 := Tropic.Op.pow Mist.kit q23 2
     let q25 := Tropic.Op.pow Mist.kit q5 3
     let q26 := DFunLike.coe V Y
     let q27 := Tropic.Op.pow Mist.kit q26 2
     let q28 := Tropic.Op.pow Mist.kit q6 3
     let q29 := DFunLike.coe V (y * v)
     let q30 := Tropic.Op.mul Mist.kit q29 q26
     let q31 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q29) (Real.log q26)) (Real.log q30)
     let q32 := Tropic.Op.mul Mist.kit q20 q23
     let q33 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q23)) (Real.log q32)
     let q34 := DFunLike.coe V (x * u * X)
     let q35 := DFunLike.coe V (t ^ 2 - Int.cast b)
     let q36 := Real.log q35
     let q37 := DFunLike.coe V (x * u)
     let q38 := Tropic.Op.mul Mist.kit q37 q6
     let q39 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q6)) (Real.log q38)
     let q40 := DFunLike.coe V (t ^ 2)
     let q41 := Real.log q40
     let q42 := Tropic.Op.pow Mist.kit r 2
     let q43 := Tropic.Op.mul Mist.kit q42 q4
     let q44 := Real.log q43
     let q45 := Tropic.Step.one Mist.kit
     let q46 := Tropic.Op.mul Mist.kit q42 q5
     let q47 := Real.log q46
     let q48 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q42) (Real.log q5)) q47
     let q49 := Tropic.Op.mul Mist.kit q42 q6
     let q50 := Real.log q49
     let q51 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q42) (Real.log q6)) q50
     let q52 := Tropic.Op.sub Mist.kit (Real.log q45) (Real.log r)
     let q53 := DFunLike.coe V (Int.cast b)
     let q54 := Real.log q53
     let q55 := Tropic.Op.sub Mist.kit q54 q36
     let q56 : (Tropic.Basis Mist.kit) := { base := 143, env := Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q8) (Tropic.fork Mist.kit 1 (fun h =>
                                              Real.log q3) fun h => q10)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q9) fun h => q12) (Tropic.fork Mist.kit 5 (fun h => Real.log q4) fun h => Real.log q5)))
                                              (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 8 (fun h => q14) fun h => Real.log q13))
                                              (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q6) fun h => q15) (Tropic.fork Mist.kit 12 (fun h => q18) fun h => q17)))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 16
                                              (Tropic.fork Mist.kit 14 (fun h => q19) (Tropic.fork Mist.kit 15 (fun h => Real.log q21) fun h => Real.log q20)) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => Real.log q22)
                                              fun h => Real.log q24) (Tropic.fork Mist.kit 19 (fun h => Real.log q23) fun h => Real.log q25))) (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h =>
                                              Real.log q27) fun h => Real.log q26) (Tropic.fork Mist.kit 23 (fun h => Real.log q28) fun h => Real.log q29)) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.add Mist.kit
                                              (Real.log q29) (Real.log q26)) fun h => q31) (Tropic.fork Mist.kit 27 (fun h => Real.log q30) fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q23)))))) (Tropic.fork Mist.kit 43
       (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 29 (fun h => q33) (Tropic.fork Mist.kit 30 (fun h => Real.log q32) fun h => Real.log q34)) (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => q36)
       fun h => Real.log q37) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.add Mist.kit (Real.log q37) (Real.log q6)) fun h => q39))) (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 37 (Tropic.fork Mist.kit 36 (fun h => Real.log q38)
       fun h => Tropic.Op.sub Mist.kit q36 q41) (Tropic.fork Mist.kit 38 (fun h => q41) fun h => Real.log q42)) (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Real.log r) fun h => Tropic.Op.add Mist.kit (Real.log q42)
       (Real.log q4)) (Tropic.fork Mist.kit 42 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q42) (Real.log q4)) q44) fun h => q44)))) (Tropic.fork Mist.kit 50 (Tropic.fork Mist.kit 46 (Tropic.fork Mist.kit 44 (fun h =>
       Tropic.Op.sub Mist.kit (Real.log q45) q44) (Tropic.fork Mist.kit 45 (fun h => Real.log q45) fun h => Tropic.Op.add Mist.kit (Real.log q42) (Real.log q5))) (Tropic.fork Mist.kit 48 (Tropic.fork Mist.kit 47 (fun h => q48) fun h => q47)
       (Tropic.fork Mist.kit 49 (fun h => Tropic.Op.sub Mist.kit (Real.log q45) q47) fun h => Tropic.Op.add Mist.kit (Real.log q42) (Real.log q6)))) (Tropic.fork Mist.kit 54 (Tropic.fork Mist.kit 52 (Tropic.fork Mist.kit 51 (fun h => q51)
       fun h => q50) (Tropic.fork Mist.kit 53 (fun h => Tropic.Op.sub Mist.kit (Real.log q45) q50) fun h => q52)) (Tropic.fork Mist.kit 56 (Tropic.fork Mist.kit 55 (fun h => q55) fun h => q54) (Tropic.fork Mist.kit 57 (fun h =>
       Tropic.Op.sub Mist.kit q54 (Real.log q45)) fun h => Tropic.Op.sub Mist.kit q41 q54))))) }
     have q57 := Tropic.spot_intro Mist.kit q56 1 (Real.log q3) 143 rfl rfl
     have q58 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q56 0 q8 143 rfl rfl) _ _ q57 _ _ (Mist.Rule.log_pow q3 3)
     have q59 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q58) 2
     have q60 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q56 2 q10 143 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 0 q8 143 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 3 q9 143 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q8)
     have q61 := Tropic.Lin.rzPlus _ _ _ q59 _ (Tropic.Lin.rzTimes _ _ _ q60 2)
     have q62 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.radd _ q56 q14 _ (@Tropic.spot_intro _ q56 8 q14 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 9 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 7 _ 143 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) 3
     have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q56 _ (@Tropic.Lin.radd _ q56 _ _ (@Tropic.spot_intro _ q56 5 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 6 _ 143 rfl rfl) _ _
       (@Tropic.spot_intro _ q56 7 _ 143 rfl rfl) rfl) 3) _ q62
     have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q56 _ (@Tropic.Lin.rscale _ q56 q12 _ (@Tropic.spot_intro _ q56 4 q12 143 rfl rfl) _ _ q57 1 2 (@Mist.Rule.log_pow q3 2)) 3) _ q63
     have q65 := Tropic.spot_intro Mist.kit q56 12 q18 143 rfl rfl
     have q66 := Tropic.spot_intro Mist.kit q56 13 q17 143 rfl rfl
     have q67 := Tropic.spot_intro Mist.kit q56 11 q15 143 rfl rfl
     have q68 := Tropic.Lin.radd Mist.kit q56 q18 (Tropic.Pack.spot (Nat.pow 143 12)) q65 q17 (Tropic.Pack.spot (Nat.pow 143 13)) q66 q15 (Tropic.Pack.spot (Nat.pow 143 11)) q67 (Tropic.Op.subRow Mist.kit q15 q17)
     have q69 := Tropic.Lin.rzNeg Mist.kit q56 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 12)) (Tropic.Pack.spot (Nat.pow 143 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 11)))) q68
     have q70 := Tropic.spot_intro Mist.kit q56 14 q19 143 rfl rfl
     have q71 := Tropic.Lin.radd _ _ _ _ q70 _ _ q66 _ _ (Tropic.spot_intro Mist.kit q56 4 q12 143 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q17)
     have q72 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q69 3) _ (Tropic.Lin.rzTimes _ _ _ q71 3)
     have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q56 _ (@Tropic.Lin.radd _ q56 _ _ (@Tropic.spot_intro _ q56 9 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 10 _ 143 rfl rfl) q15 _
       (@Tropic.spot_intro _ q56 11 q15 143 rfl rfl) rfl) 3) _ q72
     have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.rscale _ q56 _ _ (@Tropic.spot_intro _ q56 15 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 16 _ 143 rfl rfl) 1 2 (@Mist.Rule.log_pow q20 2))) _
       (@Tropic.Lin.rzPlus _ q56 _ (@Tropic.Lin.rscale _ q56 _ _ (@Tropic.spot_intro _ q56 17 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 5 _ 143 rfl rfl) 1 3 (@Mist.Rule.log_pow q4 3)) _ (@Tropic.Lin.req _ q56 _ _
       (@Tropic.spot_intro _ q56 15 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 17 _ 143 rfl rfl) (@Mist.Rule.eq_log q21 q22 hy)))
     have q75 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q61 _ q64) _ (Tropic.Lin.rzPlus _ _ _ q73 _ q74)
     have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.rscale _ q56 _ _ (@Tropic.spot_intro _ q56 18 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 19 _ 143 rfl rfl) 1 2 (@Mist.Rule.log_pow q23 2))) _
       (@Tropic.Lin.rzPlus _ q56 _ (@Tropic.Lin.rscale _ q56 _ _ (@Tropic.spot_intro _ q56 20 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 6 _ 143 rfl rfl) 1 3 (@Mist.Rule.log_pow q5 3)) _ (@Tropic.Lin.req _ q56 _ _
       (@Tropic.spot_intro _ q56 18 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 20 _ 143 rfl rfl) (@Mist.Rule.eq_log q24 q25 hv)))
     have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.rscale _ q56 _ _ (@Tropic.spot_intro _ q56 21 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 22 _ 143 rfl rfl) 1 2 (@Mist.Rule.log_pow q26 2))) _
       (@Tropic.Lin.rzPlus _ q56 _ (@Tropic.Lin.rscale _ q56 _ _ (@Tropic.spot_intro _ q56 23 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 10 _ 143 rfl rfl) 1 3 (@Mist.Rule.log_pow q6 3)) _ (@Tropic.Lin.req _ q56 _ _
       (@Tropic.spot_intro _ q56 21 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 23 _ 143 rfl rfl) (@Mist.Rule.eq_log q27 q28 hY)))
     have q78 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.radd _ q56 _ _ (@Tropic.spot_intro _ q56 24 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 22 _ 143 rfl rfl) _ _
       (@Tropic.spot_intro _ q56 25 _ 143 rfl rfl) rfl)) 2
     have q79 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.req _ q56 q9 _ (Tropic.spot_intro Mist.kit q56 3 q9 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 27 _ 143 rfl rfl) (@Mist.Rule.eq_log q2 q30 (@Mist.Abs.mul _ _ V _ Y))) 2
     have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q56 _ (@Tropic.Lin.radd _ q56 q31 _ (@Tropic.spot_intro _ q56 26 q31 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 27 _ 143 rfl rfl) _ _
       (@Tropic.spot_intro _ q56 25 _ 143 rfl rfl) (@Tropic.Op.subRow _ _ _)) 2) _ q79
     have q81 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.radd _ q56 _ _ (@Tropic.spot_intro _ q56 16 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 19 _ 143 rfl rfl) _ _
       (@Tropic.spot_intro _ q56 28 _ 143 rfl rfl) rfl)) 2
     have q82 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.req _ q56 _ _ (@Tropic.spot_intro _ q56 24 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 30 _ 143 rfl rfl) (@Mist.Rule.eq_log q29 q32 (@Mist.Abs.mul _ _ V y v))) 2
     have q83 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q56 _ (@Tropic.Lin.radd _ q56 q33 _ (@Tropic.spot_intro _ q56 29 q33 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 30 _ 143 rfl rfl) _ _
       (@Tropic.spot_intro _ q56 28 _ 143 rfl rfl) (@Tropic.Op.subRow _ _ _)) 2) _ q82
     have q84 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q78 _ q80) _ (Tropic.Lin.rzPlus _ _ _ q81 _ q83)
     have q85 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q76 _ q77) _ q84
     have q86 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q75 _ q85)
     have q90 := fun (q88 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q45 r)) => @Iff.mp (r < 1) _ (Tropic.Op.ltNot Mist.kit r q45) hr (@Iff.mpr _ _ (@Tropic.Op.leSub _ q45 r) q88)
     have q94 := fun (q91 : ¬Tropic.Good Mist.kit true false q42) => have q92 := (Tropic.Step.prod_sign _ _ _ _ rfl true false (Tropic.Step.sign_cover _ _ q91) (@And.left _ _ (@Mist.Abs.basic _ _ V X)) :);
       have q93 := (Mist.Rule.bridge_nn q45 q49 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q45 q49) hX) q92 :); (Mist.Rule.bridge_pn q45 r false q90 hr0 q93 :)
     have q99 := fun (q87 : Tropic.Good Mist.kit false false q4) => have q95 := (@Iff.mpr (Tropic.Good Mist.kit false false q22) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q22 2 rfl) q87 :);
       have q96 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q4 q22 1 rfl true) (Tropic.Step.of_zero _ _ true q95) :); have q97 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q94) q96 :);
       have q98 := (Mist.Rule.bridge_nn q45 q43 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q45 q43) hx) q97 :); (Mist.Rule.bridge_pn q45 r false q90 hr0 q98 :)
     have q105 := fun (q100 : Tropic.Good Mist.kit false false q5) => have q101 := (@Iff.mpr (Tropic.Good Mist.kit false false q25) (Tropic.Good Mist.kit false false q5) (Tropic.Step.pow_zero_link Mist.kit q5 q25 2 rfl) q100 :);
       have q102 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q5 q25 1 rfl true) (Tropic.Step.of_zero _ _ true q101) :); have q103 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q94) q102 :);
       have q104 := (Mist.Rule.bridge_nn q45 q46 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q45 q46) hu) q103 :); (Mist.Rule.bridge_pn q45 r false q90 hr0 q104 :)
     have q106 := Tropic.Step.prod_nz Mist.kit q4 q5 q13 rfl q99 q105
     have q107 := Tropic.Step.of_zero Mist.kit q14 false (Mist.Rule.log_mul _ _ _ rfl q106)
     have q108 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro Mist.kit q56 8 q14 143 rfl rfl) q107
     have q109 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 143 8)) q108 3
     have q115 := fun (q110 : Tropic.Good Mist.kit false false q6) => have q111 := (@Iff.mpr (Tropic.Good Mist.kit false false q28) (Tropic.Good Mist.kit false false q6) (Tropic.Step.pow_zero_link Mist.kit q6 q28 2 rfl) q110 :);
       have q112 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q6 q28 1 rfl true) (Tropic.Step.of_zero _ _ true q111) :); have q113 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q94) q112 :);
       have q114 := (Mist.Rule.bridge_nn q45 q49 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q45 q49) hX) q113 :); (Mist.Rule.bridge_pn q45 r false q90 hr0 q114 :)
     have q116 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q106 q115)
     have q117 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q65 (Tropic.Step.of_zero Mist.kit q18 false q116)
     have q118 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 143 12)) q117 3
     have q119 := Tropic.Lin.plus _ _ _ _ _ q86 _ (Tropic.Lin.plus _ _ _ _ _ q109 _ q118)
     have q121 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.radd _ q56 _ _ (@Tropic.spot_intro _ q56 5 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 6 _ 143 rfl rfl) _ _
       (@Tropic.spot_intro _ q56 7 _ 143 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q56 q14 _ (Tropic.spot_intro Mist.kit q56 8 q14 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 9 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 7 _ 143 rfl rfl)
       (@Tropic.Op.subRow _ _ _))
     have q122 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.radd _ q56 _ _ (@Tropic.spot_intro _ q56 9 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 10 _ 143 rfl rfl) q15 _ q67 rfl)) _ q68
     have q123 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.rscale _ q56 _ _ (@Tropic.spot_intro _ q56 39 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 40 _ 143 rfl rfl) 1 2 (@Mist.Rule.log_pow r 2))) 3
     have q124 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q56 _ q71) _ q123
     have q125 := Tropic.spot_intro Mist.kit q56 43 q44 143 rfl rfl
     have q126 := Tropic.spot_intro Mist.kit q56 42 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q42) (Real.log q4)) q44) 143 rfl rfl
     have q127 := Tropic.spot_intro Mist.kit q56 41 (Tropic.Op.add Mist.kit (Real.log q42) (Real.log q4)) 143 rfl rfl
     have q128 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q42) (Real.log q4)) q44
     have q129 := Tropic.Lin.radd _ _ _ _ q126 _ _ q125 _ _ q127 q128
     have q130 := Tropic.spot_intro Mist.kit q56 45 (Real.log q45) 143 rfl rfl
     have q131 := Tropic.spot_intro Mist.kit q56 44 (Tropic.Op.sub Mist.kit (Real.log q45) q44) 143 rfl rfl
     have q132 := Tropic.Lin.radd _ _ _ _ q131 _ _ q125 _ _ q130 (Tropic.Op.subRow Mist.kit (Real.log q45) q44)
     have q133 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q129) _ q132
     have q134 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q56 _ _ (@Tropic.spot_intro _ q56 39 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 5 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 41 _ 143 rfl rfl) rfl) _ q133
     have q135 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q121 _ q122) _ (Tropic.Lin.rzPlus _ _ _ q124 _ q134)
     have q136 := Tropic.spot_intro Mist.kit q56 39 (Real.log q42) 143 rfl rfl
     have q137 := Tropic.spot_intro Mist.kit q56 6 (Real.log q5) 143 rfl rfl
     have q138 := Tropic.Lin.radd _ _ _ _ q136 _ _ q137 _ _ (@Tropic.spot_intro _ q56 46 _ 143 rfl rfl) rfl
     have q139 := Tropic.spot_intro Mist.kit q56 47 q48 143 rfl rfl
     have q140 := Tropic.spot_intro Mist.kit q56 48 q47 143 rfl rfl
     have q141 := Tropic.spot_intro Mist.kit q56 46 (Tropic.Op.add Mist.kit (Real.log q42) (Real.log q5)) 143 rfl rfl
     have q142 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q42) (Real.log q5)) q47
     have q143 := Tropic.Lin.radd _ _ _ _ q139 _ _ q140 _ _ q141 q142
     have q144 := Tropic.Lin.rzPlus _ _ _ q138 _ (Tropic.Lin.rzNeg _ _ _ q143)
     have q145 := Tropic.spot_intro Mist.kit q56 10 (Real.log q6) 143 rfl rfl
     have q146 := Tropic.Lin.radd _ _ _ _ q136 _ _ q145 _ _ (@Tropic.spot_intro _ q56 50 _ 143 rfl rfl) rfl
     have q147 := Tropic.spot_intro Mist.kit q56 51 q51 143 rfl rfl
     have q148 := Tropic.spot_intro Mist.kit q56 52 q50 143 rfl rfl
     have q149 := Tropic.spot_intro Mist.kit q56 50 (Tropic.Op.add Mist.kit (Real.log q42) (Real.log q6)) 143 rfl rfl
     have q150 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q42) (Real.log q6)) q50
     have q151 := Tropic.Lin.radd _ _ _ _ q147 _ _ q148 _ _ q149 q150
     have q152 := Tropic.Lin.rzPlus _ _ _ q146 _ (Tropic.Lin.rzNeg _ _ _ q151)
     have q153 := Tropic.spot_intro Mist.kit q56 49 (Tropic.Op.sub Mist.kit (Real.log q45) q47) 143 rfl rfl
     have q154 := Tropic.Lin.radd _ _ _ _ q153 _ _ q140 _ _ q130 (Tropic.Op.subRow Mist.kit (Real.log q45) q47)
     have q155 := Tropic.Lin.rzPlus _ _ _ q144 _ (Tropic.Lin.rzPlus _ _ _ q154 _ q152)
     have q156 := Tropic.spot_intro Mist.kit q56 54 q52 143 rfl rfl
     have q157 := Tropic.spot_intro Mist.kit q56 40 (Real.log r) 143 rfl rfl
     have q158 := Tropic.Op.subRow Mist.kit (Real.log q45) (Real.log r)
     have q159 := Tropic.Lin.radd _ _ _ _ q156 _ _ q157 _ _ q130 q158
     have q160 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q159) 6
     have q161 := Tropic.spot_intro Mist.kit q56 53 (Tropic.Op.sub Mist.kit (Real.log q45) q50) 143 rfl rfl
     have q162 := Tropic.Lin.radd _ _ _ _ q161 _ _ q148 _ _ q130 (Tropic.Op.subRow Mist.kit (Real.log q45) q50)
     have q163 := Tropic.spot_intro Mist.kit q56 38 q41 143 rfl rfl
     have q164 := Mist.Rule.eq_log _ _ (@Mist.Abs.pow ℂ Complex.instField V t 2)
     have q165 := Tropic.Lin.req _ _ _ _ q163 _ _ (Tropic.spot_intro Mist.kit q56 4 q12 143 rfl rfl) q164
     have q166 := Tropic.spot_intro Mist.kit q56 56 q54 143 rfl rfl
     have q167 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q56 57 _ 143 rfl rfl) _ _ q130 _ _ q166 (Tropic.Op.subRow Mist.kit q54 (Real.log q45))
     have q168 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q56 58 _ 143 rfl rfl) _ _ q166 _ _ q163 (Tropic.Op.subRow Mist.kit q41 q54)
     have q169 := Tropic.Lin.rzPlus _ _ _ q168 _ (Tropic.Lin.rzPlus _ _ _ q165 _ q167)
     have q170 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q162 _ q160) _ q169
     have q171 := Tropic.Lin.rzPlus _ _ _ q135 _ (Tropic.Lin.rzPlus _ _ _ q155 _ q170)
     have q172 := Tropic.Step.of_zero Mist.kit q14 true (Mist.Rule.log_mul _ _ _ rfl q106)
     have q173 := Tropic.Lin.ofGood Mist.kit q56 true q19 true q14 (Tropic.Pack.spot (Nat.pow 143 8)) (Tropic.spot_intro Mist.kit q56 8 q14 143 rfl rfl) q172
     have q174 := Tropic.Lin.ofGood Mist.kit q56 true q19 true q18 (Tropic.Pack.spot (Nat.pow 143 12)) q65 (Tropic.Step.of_zero Mist.kit q18 true q116)
     have q175 := Tropic.Lin.plus Mist.kit q56 true q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 8))) q173 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 12))) q174
     have q176 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q171) _ q175
     have q180 := fun (q177 : Tropic.Good Mist.kit false false q42) => have q178 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q177) (@And.left _ _ (@Mist.Abs.basic _ _ V X)) :);
       have q179 := (Mist.Rule.bridge_nn q45 q49 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q45 q49) hX) q178 :); (Mist.Rule.bridge_pn q45 r false q90 hr0 q179 :)
     have q181 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q180 q99)
     have q182 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q42) (Real.log q4)) q44) false q181
     have q183 := Tropic.Step.of_zero Mist.kit (Real.log q45) true Real.log_one
     have q184 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 45))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q130 q183) 4
     have q185 := Mist.Rule.bridge_lr q45 q43 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q45 q43) hx) (Mist.Rule.bridge_pn q45 r false q90 hr0)
     have q186 := Tropic.Lin.ofGood _ _ true q19 true _ _ q131 q185
     have q187 := Tropic.Lin.plus _ _ _ _ _ q184 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 44))) q186
     have q188 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 143 42)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q126 q182) _ q187
     have q189 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q180 q105)
     have q190 := Tropic.Lin.ofGood Mist.kit q56 true q19 false q48 (Tropic.Pack.spot (Nat.pow 143 47)) q139 (Tropic.Step.of_zero Mist.kit q48 false q189)
     have q191 := Mist.Rule.bridge_lr q45 q46 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q45 q46) hu) (Mist.Rule.bridge_pn q45 r false q90 hr0)
     have q192 := Tropic.Lin.ofGood _ _ true q19 true _ _ q153 q191
     have q193 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q180 q115)
     have q194 := Tropic.Lin.ofGood Mist.kit q56 true q19 false q51 (Tropic.Pack.spot (Nat.pow 143 51)) q147 (Tropic.Step.of_zero Mist.kit q51 false q193)
     have q195 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 49))) q192 (Tropic.Pack.spot (Nat.pow 143 51)) q194
     have q196 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 143 47)) q190 _ q195
     have q197 := Mist.Rule.bridge_lr q45 q49 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q45 q49) hX) (Mist.Rule.bridge_pn q45 r false q90 hr0)
     have q198 := Tropic.Lin.ofGood _ _ true q19 true _ _ q161 q197
     have q201 := fun (q199 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q45 r)) => @Iff.mp (r < 1) _ (Tropic.Op.ltNot Mist.kit r q45) hr (@Iff.mpr _ _ (@Tropic.Op.leSub _ q45 r) (@Tropic.Step.sign_cover _ _ q199))
     have q206 := fun (q202 : Tropic.Good Mist.kit true true r) => have q203 := (@Iff.mpr (Tropic.Good Mist.kit false false q42) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r q42 1 rfl)
       (Tropic.Step.sign_zero Mist.kit r hr0 q202) :); have q204 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q203) (@And.left _ _ (@Mist.Abs.basic _ _ V X)) :); have q205 := (Mist.Rule.bridge_nn q45 q49 true
       (@Iff.mp _ _ (@Tropic.Op.leSub _ q45 q49) hX) q204 :); (Mist.Rule.bridge_pn q45 r false q90 hr0 q205 :)
     have q207 := Mist.Rule.bridge_l q45 r false (Classical.byContradiction q201) q206
     have q208 := Tropic.Lin.ofGood _ _ true q19 false _ _ q156 q207
     have q209 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 143 54)) q208 6
     have q210 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 53))) q198 _ q209
     have q212 := Tropic.spot_intro Mist.kit q56 31 (Real.log q34) 143 rfl rfl
     have q213 := Tropic.spot_intro Mist.kit q56 32 q36 143 rfl rfl
     have q214 := Mist.Rule.eq_log _ _ (@congrArg _ ℝ _ _ (DFunLike.coe V) prod)
     have q215 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.req _ _ _ _ q212 _ _ q213 q214) _ (@Tropic.Lin.radd _ q56 _ _ (@Tropic.spot_intro _ q56 33 _ 143 rfl rfl) _ _ q145 _ _ (@Tropic.spot_intro _ q56 34 _ 143 rfl rfl) rfl)
     have q216 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q56 _ q71) _ q215
     have q217 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q56 _ _ q212 _ _ (@Tropic.spot_intro _ q56 36 _ 143 rfl rfl) (@Mist.Rule.eq_log q34 q38 (@Mist.Abs.mul _ _ V _ X)))
     have q218 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.radd _ q56 q39 _ (@Tropic.spot_intro _ q56 35 q39 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 36 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 34 _ 143 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q217
     have q219 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q56 _ _ (@Tropic.spot_intro _ q56 33 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 9 _ 143 rfl rfl) (@Mist.Rule.eq_log q37 q13 (@Mist.Abs.mul _ _ V x u)))
     have q220 := Tropic.spot_intro Mist.kit q56 37 (Tropic.Op.sub Mist.kit q36 q41) 143 rfl rfl
     have q221 := Tropic.Lin.radd _ _ _ _ q220 _ _ q163 _ _ q213 (Tropic.Op.subRow Mist.kit q36 q41)
     have q222 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q221) _ (Tropic.Lin.rzPlus _ _ _ q219 _ q165)
     have q223 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q122 _ q216) _ (Tropic.Lin.rzPlus _ _ _ q218 _ q222)
     have q224 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q223) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 12))) q174
     have q225 := Tropic.spot_intro Mist.kit q56 35 q39 143 rfl rfl
     have q227 := Mist.Rule.eq_sign _ _ false (@Mist.Abs.mul ℂ Complex.instField V x u)
     have q228 := @Iff.mp (Tropic.Good Mist.kit true false q37) (Tropic.Good Mist.kit true false q13) q227 (@And.left _ _ (@Mist.Abs.basic _ _ V _))
     have q229 := And.left (@Mist.Abs.basic ℂ Complex.instField V X)
     have q230 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q16) _ false q228 q229
     have q231 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.mul ℂ Complex.instField V x u)
     have q235 := fun (q226 : Tropic.Good Mist.kit false false q37) => have q232 := (@Iff.mp (Tropic.Good Mist.kit true true q37) (Tropic.Good Mist.kit true true q13) q231 (Tropic.Step.of_zero Mist.kit q37 true q226) :);
       have q233 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q16) _ false q232 q229 :); (Tropic.Step.prod_nz _ _ _ _ rfl q106 q115 (Tropic.Step.sign_zero _ _ q230 q233) :)
     have q236 := Tropic.Step.prod_nz Mist.kit q37 q6 q38 rfl q235 q115
     have q237 := Tropic.Step.of_zero Mist.kit q39 false (Mist.Rule.log_mul _ _ _ rfl q236)
     let q239 := Tropic.Op.sub Mist.kit q35 q40
     have q242 := Mist.Rule.eq_sign _ _ false (@Mist.Abs.mul ℂ Complex.instField V (x * u) X)
     have q243 := Mist.Rule.eq_sign _ _ false (@congrArg _ ℝ _ _ (DFunLike.coe V) prod)
     have q244 := @Iff.mpr (Tropic.Good Mist.kit true false q34) (Tropic.Good Mist.kit true false q35) q243 (@And.left _ _ (@Mist.Abs.basic _ _ V _))
     have q245 := @Iff.mp (Tropic.Good Mist.kit true false q34) (Tropic.Good Mist.kit true false q38) q242 q244
     have q246 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.mul ℂ Complex.instField V (x * u) X)
     have q247 := Mist.Rule.eq_sign _ _ true (@congrArg _ ℝ _ _ (DFunLike.coe V) prod)
     have q249 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (Tropic.Lin.req _ _ _ _ q212 _ _ q213 q214)) _ (@Tropic.Lin.rzPlus _ q56 _ q123 _ (@Tropic.Lin.radd _ q56 _ _ q136 _ _
       (@Tropic.spot_intro _ q56 5 _ 143 rfl rfl) _ _ q127 rfl))
     have q250 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q121 _ q249) _ (@Tropic.Lin.rzPlus _ q56 _ q133 _ (@Tropic.Lin.rzPlus _ q56 _ q138 _ (@Tropic.Lin.rzPlus _ q56 _ (Tropic.Lin.rzNeg _ _ _ q143) _ q154)))
     have q251 := Tropic.Lin.rzPlus _ _ _ q160 _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.radd _ q56 _ _ (@Tropic.spot_intro _ q56 33 _ 143 rfl rfl) _ _ q145 _ _ (@Tropic.spot_intro _ q56 34 _ 143 rfl rfl) rfl))
     have q252 := Tropic.Lin.rzPlus _ _ _ q152 _ (Tropic.Lin.rzPlus _ _ _ q162 _ q251)
     have q253 := Tropic.spot_intro Mist.kit q56 55 q55 143 rfl rfl
     have q254 := Tropic.Lin.radd Mist.kit q56 q55 (Tropic.Pack.spot (Nat.pow 143 55)) q253 q36 (Tropic.Pack.spot (Nat.pow 143 32)) q213 q54 (Tropic.Pack.spot (Nat.pow 143 56)) q166 (Tropic.Op.subRow Mist.kit q54 q36)
     have q255 := Tropic.Lin.rzNeg Mist.kit q56 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 55)) (Tropic.Pack.spot (Nat.pow 143 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 56)))) q254
     have q256 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q56 _ _ (@Tropic.spot_intro _ q56 33 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 9 _ 143 rfl rfl) (@Mist.Rule.eq_log q37 q13 (@Mist.Abs.mul ℂ Complex.instField V x u))) _ q167
     have q257 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q56 _ (@Tropic.Lin.radd _ q56 q39 _ q225 _ _ (@Tropic.spot_intro _ q56 36 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 34 _ 143 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
       (@Tropic.Lin.req _ q56 _ _ q212 _ _ (@Tropic.spot_intro _ q56 36 _ 143 rfl rfl) (@Mist.Rule.eq_log q34 q38 (@Mist.Abs.mul ℂ Complex.instField V (x * u) X)))) _ (Tropic.Lin.rzPlus _ _ _ q255 _ q256)
     have q258 := Tropic.Lin.rzPlus _ _ _ q250 _ (Tropic.Lin.rzPlus _ _ _ q252 _ q257)
     have q259 := Tropic.Lin.ofGood _ _ _ q52 _ _ _ (Tropic.spot_intro Mist.kit q56 8 q14 143 rfl rfl) q172
     have q260 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 8))) q259 (Tropic.Pack.spot (Nat.pow 143 42)) (@Tropic.Lin.ofGood _ q56 _ q52 _ _ _ q126 q182)
     have q261 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q52 _ q258) _ q260
     have q262 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 45))) (Tropic.Lin.ofGood _ _ _ q52 _ _ _ q130 q183) 4
     have q263 := Tropic.Lin.ofGood _ _ _ q52 _ _ _ q139 (Tropic.Step.of_zero Mist.kit q48 false q189)
     have q264 := Tropic.Lin.ofGood _ _ true q52 true _ _ q131 q185
     have q265 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 44))) q264 (Tropic.Pack.spot (Nat.pow 143 47)) q263
     have q266 := Tropic.Lin.plus _ _ _ _ _ q261 _ (Tropic.Lin.plus _ _ _ _ _ q262 _ q265)
     have q267 := Tropic.Step.of_zero Mist.kit q39 true (Mist.Rule.log_mul _ _ _ rfl q236)
     have q268 := Tropic.Lin.ofGood Mist.kit q56 true q52 true q39 (Tropic.Pack.spot (Nat.pow 143 35)) q225 q267
     have q274 := fun (q271 : Tropic.Good Mist.kit true true q35) => have q272 := (Tropic.Step.sign_zero _ _ q245 (@Iff.mp _ _ q246 (@Iff.mpr _ _ q247 q271)) :); (Tropic.Step.prod_nz Mist.kit q37 q6 q38 (@Eq.refl ℝ q38) q235 q115 q272 :)
     have q280 := Tropic.Lin.ofGood _ _ _ q52 _ _ _ q147 (Tropic.Step.of_zero Mist.kit q51 false q193)
     have q281 := Tropic.Lin.ofGood _ _ true q52 true _ _ q161 q197
     have q282 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 143 51)) q280 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 53))) q281
     have q283 := Tropic.Lin.ofGood _ _ true q52 true _ _ q153 q191
     have q284 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 49))) q283 _ q282
     have q287 := fun (q248 : ¬DFunLike.coe V (t ^ 2 - Int.cast b) ≤ q40) => have q269 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q53 q35)) (Tropic.Op.eqSub Mist.kit q53 q35) (@Tropic.Op.orElim _ _
       (@And.left _ _ (@Mist.Ultra.sub _ _ V _ _ qi1)) q248) :); have q270 := (Tropic.Step.of_zero Mist.kit q55 false (Mist.Rule.bridge_eq _ _ q269) :); have q275 := (Mist.Rule.bridge_np q53 q35 false
       (Tropic.Step.of_zero _ _ false q269) q274 :); have q276 := (Mist.Rule.bridge_lr q53 q45 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q53 q45) (@Mist.Ultra.int _ _ V qi1 b)) q275 :); have q277 := (Tropic.Lin.ofGood _ _ true q52 true _ _
       (@Tropic.spot_intro _ q56 57 _ 143 rfl rfl) q276 :); have q278 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 143 55)) (Tropic.Lin.ofGood _ _ _ q52 _ _ _ q253 q270) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 143 57))) q277 :); have q279 := (Tropic.Lin.plus Mist.kit q56 true q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 35))) q268 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 55)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 143 57)))) q278 :); have q285 := (Tropic.Lin.plus _ _ _ _ _ q266 _ (Tropic.Lin.plus _ _ _ _ _ q284 _ q279) :);
       (Tropic.Lin.finish Mist.kit q56 true q52 true (Tropic.Pack.spot (Nat.pow 143 54)) q156 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 5)) (Tropic.Pack.spot (Nat.pow 143 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 143 8)) (Tropic.Pack.spot (Nat.pow 143 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 31)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 143 32))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 39)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 143 40)) 2)))) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 39)) (Tropic.Pack.spot (Nat.pow 143 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 41))))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 42)) (Tropic.Pack.spot (Nat.pow 143 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 41))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 143 44)) (Tropic.Pack.spot (Nat.pow 143 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 45))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 39))
          (Tropic.Pack.spot (Nat.pow 143 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 46)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 47)) (Tropic.Pack.spot
          (Nat.pow 143 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 46))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 49)) (Tropic.Pack.spot (Nat.pow 143 48))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 143 45)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 39)) (Tropic.Pack.spot (Nat.pow 143 10))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 143 50)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 51)) (Tropic.Pack.spot (Nat.pow 143 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 50)))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 53)) (Tropic.Pack.spot (Nat.pow 143 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 45)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 54)) (Tropic.Pack.spot (Nat.pow 143 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 45))))) 6) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 143 33)) (Tropic.Pack.spot (Nat.pow 143 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 34)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 143 35)) (Tropic.Pack.spot (Nat.pow 143 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 34)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 31)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 36)))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 55)) (Tropic.Pack.spot (Nat.pow 143 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 56))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 57)) (Tropic.Pack.spot (Nat.pow 143 45)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 56))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 8))) (Tropic.Pack.spot (Nat.pow 143 42)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 143 45))) 4) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 44))) (Tropic.Pack.spot (Nat.pow 143 47))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 143 49))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 51)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 53))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 35))) (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 143 55)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 57))))))) q285 5 (@Tropic.checked _ q56 _ 143 rfl rfl) (Mist.Rule.bridge_s q45 r false q90 q206) :)
     have q288 := @Iff.mp _ (Tropic.Good Mist.kit true true q239) (Tropic.Op.leSub Mist.kit q35 q40) (Classical.byContradiction q287)
     have q292 := fun (q241 : Tropic.Good Mist.kit true true q40) => have q289 := (@Iff.mpr (Tropic.Good Mist.kit true true q34) (Tropic.Good Mist.kit true true q35) q247 (Mist.Rule.bridge_nn q35 q40 true q288 q241) :);
       have q290 := (@Iff.mp (Tropic.Good Mist.kit true true q34) (Tropic.Good Mist.kit true true q38) q246 q289 :); (Tropic.Step.prod_nz Mist.kit q37 q6 q38 (@Eq.refl ℝ q38) q235 q115 (Tropic.Step.sign_zero _ _ q245 q290) :)
     have q310 := fun (q120 : ¬Tropic.Good Mist.kit true true q19) => have q297 := (fun (q211 : ¬q40 ≤ q53) => have q238 := (Tropic.Op.orElim _ _ (@And.right _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ V _ _ qi1))) q211 :);
       have q240 := (@Iff.mp _ (Tropic.Good Mist.kit false false q239) (Tropic.Op.eqSub Mist.kit q35 q40) q238 :); have q293 := (Mist.Rule.bridge_l q35 q40 false (Tropic.Step.of_zero _ _ false q240) q292 :);
       have q294 := (Tropic.Lin.ofGood _ _ true q19 false _ _ q220 q293 :); have q295 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 143 35)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q225 q237) (Tropic.Pack.spot (Nat.pow 143 37)) q294 :);
       (Tropic.Lin.finish Mist.kit q56 true q19 true (Tropic.Pack.spot (Nat.pow 143 14)) q70 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 143 9)) (Tropic.Pack.spot (Nat.pow 143 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 12)) (Tropic.Pack.spot
       (Nat.pow 143 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 14)) (Tropic.Pack.spot (Nat.pow 143 13)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 31)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 32)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 143 33)) (Tropic.Pack.spot (Nat.pow 143 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 34))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 143 35)) (Tropic.Pack.spot (Nat.pow 143 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 34))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 31)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 143 36)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 37)) (Tropic.Pack.spot (Nat.pow 143 38))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 143 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 38))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 4)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 35)) (Tropic.Pack.spot (Nat.pow 143 37))))
       (Tropic.Lin.plus _ _ _ _ _ q224 _ q295) 0 (@Tropic.checked _ q56 _ 143 rfl rfl) q120 :) :); have q298 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q40 q53)) (Tropic.Op.leSub Mist.kit q40 q53)
       (Classical.byContradiction q297) :); have q299 := (Tropic.Lin.ofGood _ _ true q19 true _ _ (@Tropic.spot_intro _ q56 58 _ 143 rfl rfl) (Mist.Rule.bridge_lr q40 q53 false q298 q292) :); have q303 := (fun
       (q300 : Tropic.Good Mist.kit true true q53) => have q301 := (@Iff.mp (Tropic.Good Mist.kit true true q34) (Tropic.Good Mist.kit true true q38) q246 (@Iff.mpr _ _ q247 (@Mist.Rule.bridge_nn q35 q40 _ q288
       (@Mist.Rule.bridge_nn q40 q53 _ q298 q300))) :); (Tropic.Step.prod_nz Mist.kit q37 q6 q38 (@Eq.refl ℝ q38) q235 q115 (Tropic.Step.sign_zero _ _ q245 q301) :) :); have q304 := (Mist.Rule.bridge_lr q53 q45 false (@Iff.mp _ _
       (@Tropic.Op.leSub _ q53 q45) (@Mist.Ultra.int _ _ V qi1 b)) q303 :); have q305 := (Tropic.Lin.ofGood _ _ true q19 true _ _ (@Tropic.spot_intro _ q56 57 _ 143 rfl rfl) q304 :); have q306 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 143 58))) q299 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 57))) q305 :); have q307 := (Tropic.Lin.plus _ _ _ _ _ q196 _ (Tropic.Lin.plus _ _ _ _ _ q210 _ q306) :);
       have q308 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q176 _ q188) _ q307 :);
       (Tropic.Lin.finish Mist.kit q56 true q19 true (Tropic.Pack.spot (Nat.pow 143 14)) q70 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 5)) (Tropic.Pack.spot (Nat.pow 143 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 143 8)) (Tropic.Pack.spot (Nat.pow 143 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 9))
          (Tropic.Pack.spot (Nat.pow 143 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 12)) (Tropic.Pack.spot (Nat.pow 143 13))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 143 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 14)) (Tropic.Pack.spot (Nat.pow 143 13))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 143 4))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 39)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 143 40)) 2)))) 3)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 39)) (Tropic.Pack.spot (Nat.pow 143 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 41)))) (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 42)) (Tropic.Pack.spot (Nat.pow 143 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 41))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 143 44)) (Tropic.Pack.spot (Nat.pow 143 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 45)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 143 39)) (Tropic.Pack.spot (Nat.pow 143 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 46)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 47))
          (Tropic.Pack.spot (Nat.pow 143 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 46)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 49)) (Tropic.Pack.spot (Nat.pow 143 48)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 45)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 39)) (Tropic.Pack.spot (Nat.pow 143 10))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 143 50)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 51)) (Tropic.Pack.spot (Nat.pow 143 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 50)))))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 53)) (Tropic.Pack.spot (Nat.pow 143 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 45)))) (Tropic.Pack.times (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 54)) (Tropic.Pack.spot (Nat.pow 143 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 45))))) 6)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 143 58)) (Tropic.Pack.spot (Nat.pow 143 56))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 38)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 38)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 143 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 57)) (Tropic.Pack.spot (Nat.pow 143 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 56))))))))) (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 12))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 42)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 143 45))) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 44)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 47)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 143 49))) (Tropic.Pack.spot (Nat.pow 143 51)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 53))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 54)) 6)) (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 58))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 57))))))) q308 0 (@Tropic.checked _ q56 _ 143 rfl rfl) q120 :)
     have q311 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q70 (Classical.byContradiction q310)
     have q312 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 14))) q311 3
     have q313 := Tropic.spot_intro Mist.kit q56 26 q31 143 rfl rfl
     have q321 := fun (q315 : Tropic.Good Mist.kit false false q20) => have q316 := (@Iff.mpr (Tropic.Good Mist.kit false false q21) (Tropic.Good Mist.kit false false q20) (Tropic.Step.pow_zero_link Mist.kit q20 q21 1 rfl) q315 :);
       have q317 := (@Iff.mp (Tropic.Good Mist.kit true true q21) (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true hy) (Tropic.Step.of_zero _ _ true q316) :); have q318 := (Iff.mp
       (Tropic.Step.pow_odd Mist.kit q4 q22 1 rfl true) q317 :); have q319 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q94) q318 :); have q320 := (Mist.Rule.bridge_nn q45 q43 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q45 q43) hx) q319 :); (Mist.Rule.bridge_pn q45 r false q90 hr0 q320 :)
     have q328 := fun (q322 : Tropic.Good Mist.kit false false q23) => have q323 := (@Iff.mpr (Tropic.Good Mist.kit false false q24) (Tropic.Good Mist.kit false false q23) (Tropic.Step.pow_zero_link Mist.kit q23 q24 1 rfl) q322 :);
       have q324 := (@Iff.mp (Tropic.Good Mist.kit true true q24) (Tropic.Good Mist.kit true true q25) (Mist.Rule.eq_sign _ _ true hv) (Tropic.Step.of_zero _ _ true q323) :); have q325 := (Iff.mp
       (Tropic.Step.pow_odd Mist.kit q5 q25 1 rfl true) q324 :); have q326 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q94) q325 :); have q327 := (Mist.Rule.bridge_nn q45 q46 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q45 q46) hu) q326 :); (Mist.Rule.bridge_pn q45 r false q90 hr0 q327 :)
     have q329 := Mist.Rule.eq_sign _ _ false (@Mist.Abs.mul ℂ Complex.instField V y v)
     have q330 := @Iff.mp (Tropic.Good Mist.kit true false q29) (Tropic.Good Mist.kit true false q32) q329 (@And.left _ _ (@Mist.Abs.basic _ _ V _))
     have q331 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.mul ℂ Complex.instField V y v)
     have q334 := fun (q314 : Tropic.Good Mist.kit false false q29) => have q332 := (@Iff.mp (Tropic.Good Mist.kit true true q29) (Tropic.Good Mist.kit true true q32) q331 (Tropic.Step.of_zero Mist.kit q29 true q314) :);
       (Tropic.Step.prod_nz Mist.kit q20 q23 q32 (@Eq.refl ℝ q32) q321 q328 (Tropic.Step.sign_zero _ _ q330 q332) :)
     have q341 := fun (q335 : Tropic.Good Mist.kit false false q26) => have q336 := (@Iff.mpr (Tropic.Good Mist.kit false false q27) (Tropic.Good Mist.kit false false q26) (Tropic.Step.pow_zero_link Mist.kit q26 q27 1 rfl) q335 :);
       have q337 := (@Iff.mp (Tropic.Good Mist.kit true true q27) (Tropic.Good Mist.kit true true q28) (Mist.Rule.eq_sign _ _ true hY) (Tropic.Step.of_zero _ _ true q336) :); have q338 := (Iff.mp
       (Tropic.Step.pow_odd Mist.kit q6 q28 1 rfl true) q337 :); have q339 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q94) q338 :); have q340 := (Mist.Rule.bridge_nn q45 q49 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q45 q49) hX) q339 :); (Mist.Rule.bridge_pn q45 r false q90 hr0 q340 :)
     have q342 := Tropic.Step.prod_nz Mist.kit q29 q26 q30 rfl q334 q341
     have q343 := Tropic.Step.of_zero Mist.kit q31 true (Mist.Rule.log_mul _ _ _ rfl q342)
     have q344 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 26))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q313 q343) 2
     have q345 := Tropic.spot_intro Mist.kit q56 29 q33 143 rfl rfl
     have q346 := Tropic.Step.prod_nz Mist.kit q20 q23 q32 rfl q321 q328
     have q347 := Tropic.Step.of_zero Mist.kit q33 true (Mist.Rule.log_mul _ _ _ rfl q346)
     have q348 := Tropic.Lin.ofGood Mist.kit q56 true q10 true q33 (Tropic.Pack.spot (Nat.pow 143 29)) q345 q347
     have q349 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 29))) q348 2
     have q350 := Tropic.Lin.plus _ _ _ _ _ q312 _ (Tropic.Lin.plus _ _ _ _ _ q344 _ q349)
     let q352 := Tropic.Op.sub Mist.kit q2 q7
     have q355 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.pow ℂ Complex.instField V t 2)
     have q356 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q3 q7 1 rfl false) (@And.left _ _ (@Mist.Abs.basic _ _ V t))
     have q363 := fun (q354 : Tropic.Good Mist.kit true true q7) => have q357 := (@Iff.mp (Tropic.Good Mist.kit false false q7) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q7 2 rfl)
       (Tropic.Step.sign_zero _ _ q356 q354) :); have q358 := (@Iff.mpr (Tropic.Good Mist.kit false false q11) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q11 1 rfl) q357 :); have q359 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q40) (Tropic.Good Mist.kit true true q11) q355 (Tropic.Step.of_zero _ _ true q358) :); have q360 := (@Iff.mpr (Tropic.Good Mist.kit true true q34) (Tropic.Good Mist.kit true true q35) q247
       (Mist.Rule.bridge_nn q35 q40 true q288 q359) :); have q361 := (@Iff.mp (Tropic.Good Mist.kit true true q34) (Tropic.Good Mist.kit true true q38) q246 q360 :);
       (Tropic.Step.prod_nz Mist.kit q37 q6 q38 (@Eq.refl ℝ q38) q235 q115 (Tropic.Step.sign_zero _ _ q245 q361) :)
     have q365 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.rscale _ q56 q12 _ (Tropic.spot_intro Mist.kit q56 4 q12 143 rfl rfl) _ _ q57 1 2 (@Mist.Rule.log_pow q3 2))) 3
     have q366 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.radd _ q56 _ _ (@Tropic.spot_intro _ q56 5 _ 143 rfl rfl) _ _ q137 _ _ (@Tropic.spot_intro _ q56 7 _ 143 rfl rfl) rfl)) 3
     have q367 := Tropic.Lin.rzPlus _ _ _ q366 _ (@Tropic.Lin.rzTimes _ q56 _ (@Tropic.Lin.radd _ q56 q14 _ (Tropic.spot_intro Mist.kit q56 8 q14 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 9 _ 143 rfl rfl) _ _
       (@Tropic.spot_intro _ q56 7 _ 143 rfl rfl) (@Tropic.Op.subRow _ _ _)) 3)
     have q368 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q56 _ (@Tropic.Lin.rzTimes _ q56 _ q58 2) _ (@Tropic.Lin.rzTimes _ q56 _ (@Tropic.Lin.rzNeg _ q56 _ q60) 2)) _ (Tropic.Lin.rzPlus _ _ _ q365 _ q367)
     have q369 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.radd _ q56 _ _ (@Tropic.spot_intro _ q56 9 _ 143 rfl rfl) _ _ q145 q15 _ q67 rfl)) 3
     have q370 := Tropic.Lin.rzPlus _ _ _ q369 _ (@Tropic.Lin.rzPlus _ q56 _ (@Tropic.Lin.rzTimes _ q56 _ q68 3) _ (@Tropic.Lin.rzTimes _ q56 _ (@Tropic.Lin.rzNeg _ q56 _ q71) 3))
     have q371 := Tropic.spot_intro Mist.kit q56 15 (Real.log q21) 143 rfl rfl
     have q372 := Tropic.spot_intro Mist.kit q56 16 (Real.log q20) 143 rfl rfl
     have q373 := Tropic.Lin.rscale _ _ _ _ q371 _ _ q372 _ _ (Mist.Rule.log_pow q20 2)
     have q374 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.rscale _ q56 _ _ (@Tropic.spot_intro _ q56 17 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 5 _ 143 rfl rfl) 1 3 (@Mist.Rule.log_pow q4 3))) _
       (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.req _ q56 _ _ q371 _ _ (@Tropic.spot_intro _ q56 17 _ 143 rfl rfl) (@Mist.Rule.eq_log q21 q22 hy)))
     have q375 := Tropic.Lin.rzPlus _ _ _ q370 _ (Tropic.Lin.rzPlus _ _ _ q373 _ q374)
     have q376 := Tropic.spot_intro Mist.kit q56 18 (Real.log q24) 143 rfl rfl
     have q377 := Tropic.spot_intro Mist.kit q56 19 (Real.log q23) 143 rfl rfl
     have q378 := Tropic.Lin.rscale _ _ _ _ q376 _ _ q377 _ _ (Mist.Rule.log_pow q23 2)
     have q379 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.rscale _ q56 _ _ (@Tropic.spot_intro _ q56 20 _ 143 rfl rfl) _ _ q137 1 3 (@Mist.Rule.log_pow q5 3))) _ (@Tropic.Lin.rzNeg _ q56 _
       (@Tropic.Lin.req _ q56 _ _ q376 _ _ (@Tropic.spot_intro _ q56 20 _ 143 rfl rfl) (@Mist.Rule.eq_log q24 q25 hv)))
     have q380 := Tropic.spot_intro Mist.kit q56 21 (Real.log q27) 143 rfl rfl
     have q381 := Tropic.spot_intro Mist.kit q56 22 (Real.log q26) 143 rfl rfl
     have q382 := Tropic.Lin.rscale _ _ _ _ q380 _ _ q381 _ _ (Mist.Rule.log_pow q26 2)
     have q383 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.rscale _ q56 _ _ (@Tropic.spot_intro _ q56 23 _ 143 rfl rfl) _ _ q145 1 3 (@Mist.Rule.log_pow q6 3))) _ (@Tropic.Lin.rzNeg _ q56 _
       (@Tropic.Lin.req _ q56 _ _ q380 _ _ (@Tropic.spot_intro _ q56 23 _ 143 rfl rfl) (@Mist.Rule.eq_log q27 q28 hY)))
     have q384 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q378 _ q379) _ (Tropic.Lin.rzPlus _ _ _ q382 _ q383)
     have q385 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.radd _ q56 q31 _ q313 _ _ (@Tropic.spot_intro _ q56 27 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 25 _ 143 rfl rfl) (@Tropic.Op.subRow _ _ _))) 2
     have q386 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q56 q9 _ (Tropic.spot_intro Mist.kit q56 3 q9 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 27 _ 143 rfl rfl) (@Mist.Rule.eq_log q2 q30 (@Mist.Abs.mul _ _ V _ Y)))
     have q387 := Tropic.Lin.rzPlus _ _ _ q385 _ (Tropic.Lin.rzTimes _ _ _ q386 2)
     have q388 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q56 _ (@Tropic.Lin.radd _ q56 _ _ (@Tropic.spot_intro _ q56 24 _ 143 rfl rfl) _ _ q381 _ _ (@Tropic.spot_intro _ q56 25 _ 143 rfl rfl) rfl) 2) _ q387
     have q389 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.radd _ q56 q33 _ q345 _ _ (@Tropic.spot_intro _ q56 30 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 28 _ 143 rfl rfl) (@Tropic.Op.subRow _ _ _))) 2
     have q390 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.req _ q56 _ _ (@Tropic.spot_intro _ q56 24 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 30 _ 143 rfl rfl) (@Mist.Rule.eq_log q29 q32
       (@Mist.Abs.mul ℂ Complex.instField V y v)))) 2
     have q391 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q56 _ (@Tropic.Lin.radd _ q56 _ _ q372 _ _ q377 _ _ (@Tropic.spot_intro _ q56 28 _ 143 rfl rfl) rfl) 2) _ (Tropic.Lin.rzPlus _ _ _ q389 _ q390)
     have q392 := Tropic.Lin.rzPlus _ _ _ q384 _ (Tropic.Lin.rzPlus _ _ _ q388 _ q391)
     have q393 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q368 _ q375) _ q392
     have q394 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro Mist.kit q56 8 q14 143 rfl rfl) q172
     have q395 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 8))) q394 3
     have q396 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q65 (Tropic.Step.of_zero Mist.kit q18 true q116)
     have q397 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 12))) q396 3
     have q398 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q393) _ (Tropic.Lin.plus _ _ _ _ _ q395 _ q397)
     have q400 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (Tropic.Lin.req _ _ _ _ q212 _ _ q213 q214)) _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.radd _ q56 _ _ (@Tropic.spot_intro _ q56 33 _ 143 rfl rfl) _ _ q145 _ _
       (@Tropic.spot_intro _ q56 34 _ 143 rfl rfl) rfl))
     have q401 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q56 _ (@Tropic.Lin.radd _ q56 _ _ (@Tropic.spot_intro _ q56 9 _ 143 rfl rfl) _ _ q145 q15 _ q67 rfl) _ q69) _ (Tropic.Lin.rzPlus _ _ _ q71 _ q400)
     have q402 := Tropic.Lin.rzPlus _ _ _ q221 _ (@Tropic.Lin.rzPlus _ q56 _ (@Tropic.Lin.req _ q56 _ _ (@Tropic.spot_intro _ q56 33 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 9 _ 143 rfl rfl) (@Mist.Rule.eq_log q37 q13
       (@Mist.Abs.mul ℂ Complex.instField V x u))) _ (@Tropic.Lin.rzNeg _ q56 _ q165))
     have q403 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q56 _ (@Tropic.Lin.radd _ q56 q39 _ q225 _ _ (@Tropic.spot_intro _ q56 36 _ 143 rfl rfl) _ _ (@Tropic.spot_intro _ q56 34 _ 143 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
       (@Tropic.Lin.req _ q56 _ _ q212 _ _ (@Tropic.spot_intro _ q56 36 _ 143 rfl rfl) (@Mist.Rule.eq_log q34 q38 (@Mist.Abs.mul ℂ Complex.instField V (x * u) X)))) _ q402
     have q404 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzPlus _ _ _ q401 _ q403)
     have q405 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ q65 (Tropic.Step.of_zero Mist.kit q18 false q116)
     have q406 := Tropic.Lin.plus _ _ _ _ _ q404 (Tropic.Pack.spot (Nat.pow 143 12)) q405
     have q407 := Tropic.Lin.ofGood _ _ true q19 true _ _ q220 (Mist.Rule.bridge_lr q35 q40 false q288 q274)
     have q408 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 35))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q225 q267) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 37))) q407
     have q410 := fun (q399 : ¬Tropic.Good Mist.kit true false q19) => Tropic.Lin.finish Mist.kit q56 true q19 false (Tropic.Pack.spot (Nat.pow 143 14)) q70 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 9)) (Tropic.Pack.spot (Nat.pow 143 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 11)))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 12)) (Tropic.Pack.spot (Nat.pow 143 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 143 14)) (Tropic.Pack.spot (Nat.pow 143 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 31)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 143 32))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 33)) (Tropic.Pack.spot (Nat.pow 143 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 34))))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 35)) (Tropic.Pack.spot (Nat.pow 143 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 34)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 143 31)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 36))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 37)) (Tropic.Pack.spot (Nat.pow 143 38)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 9)))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 143 38)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 4))))))))) (Tropic.Pack.spot (Nat.pow 143 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 35))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 143 37))))) (Tropic.Lin.plus _ _ _ _ _ q406 _ q408) 0 (@Tropic.checked _ q56 _ 143 rfl rfl) q399
     have q411 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q70 (Classical.byContradiction q410)
     have q412 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 143 14)) q411 3
     have q413 := Tropic.Step.of_zero Mist.kit q31 false (Mist.Rule.log_mul _ _ _ rfl q342)
     have q414 := Tropic.Lin.ofGood Mist.kit q56 true q10 false q31 (Tropic.Pack.spot (Nat.pow 143 26)) q313 q413
     have q415 := Tropic.Lin.times Mist.kit q56 true q10 (Tropic.Pack.spot (Nat.pow 143 26)) q414 2
     have q416 := Tropic.Step.of_zero Mist.kit q33 false (Mist.Rule.log_mul _ _ _ rfl q346)
     have q417 := Tropic.Lin.ofGood Mist.kit q56 true q10 false q33 (Tropic.Pack.spot (Nat.pow 143 29)) q345 q416
     have q418 := Tropic.Lin.times Mist.kit q56 true q10 (Tropic.Pack.spot (Nat.pow 143 29)) q417 2
     have q419 := Tropic.Lin.plus _ _ _ _ _ q412 _ (Tropic.Lin.plus _ _ _ _ _ q415 _ q418)
     have q421 := fun (q364 : ¬Tropic.Good Mist.kit true true q10) => Tropic.Lin.finish Mist.kit q56 true q10 true (Tropic.Pack.spot (Nat.pow 143 2)) (Tropic.spot_intro Mist.kit q56 2 q10 143 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 143 1)) 3))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 2)) (Tropic.Pack.spot (Nat.pow 143 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 3))))) 2))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 1)) 2)))) 3) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 5)) (Tropic.Pack.spot (Nat.pow 143 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 7))))) 3) (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 8)) (Tropic.Pack.spot (Nat.pow 143 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 7)))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 9)) (Tropic.Pack.spot (Nat.pow 143 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 11))))) 3) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 12)) (Tropic.Pack.spot (Nat.pow 143 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 11)))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 14)) (Tropic.Pack.spot (Nat.pow 143 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 4))))) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 143 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 16)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 17)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 5)) 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 17))))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 19)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 6)) 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 18)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 143 20))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 22)) 2))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 10)) 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 143 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 23)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 24)) (Tropic.Pack.spot
       (Nat.pow 143 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 25)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 26)) (Tropic.Pack.spot
       (Nat.pow 143 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 25))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 27))))) 2)))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 16)) (Tropic.Pack.spot (Nat.pow 143 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 28)))) 2) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 29)) (Tropic.Pack.spot (Nat.pow 143 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 28))))) 2) (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 30))))) 2)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 8))) 3)
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 12))) 3))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 14)) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 26)) 2)
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 29)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q398 _ q419) 1 (@Tropic.checked _ q56 _ 143 rfl rfl) q364
     have q423 := fun (q353 : ¬Tropic.Good Mist.kit true true q352) => Mist.Rule.bridge_s _ _ false q353 q363 (Classical.byContradiction q421)
     let q427 := Tropic.Op.sub Mist.kit q11 q16
     have q431 := fun (q428 : Tropic.Good Mist.kit true true q11) => have q429 := (@Iff.mp (Tropic.Good Mist.kit true true q34) (Tropic.Good Mist.kit true true q38) q246 (@Iff.mpr _ _ q247 (@Mist.Rule.bridge_nn q35 q40 _ q288
       (@Iff.mpr _ _ q355 q428))) :); (Tropic.Step.prod_nz Mist.kit q37 q6 q38 (@Eq.refl ℝ q38) q235 q115 (Tropic.Step.sign_zero _ _ q245 q429) :)
     have q433 := fun (q426 : ¬Tropic.Good Mist.kit true false q427) => Mist.Rule.bridge_sr _ _ false q426 q431 (Classical.byContradiction q410)
     have q437 := fun (q435 : Tropic.Good Mist.kit true true q16) => Tropic.Step.prod_nz _ _ _ _ rfl q106 q115 (Tropic.Step.sign_zero _ _ q230 q435)
     have q439 := fun (q434 : ¬Tropic.Good Mist.kit true true q427) => Mist.Rule.bridge_s _ _ false q434 q437 (Classical.byContradiction q310)
     have q440 := Tropic.Step.sign_zero _ _ (Classical.byContradiction q433) (Classical.byContradiction q439)
     have q441 := @Iff.mpr _ (Tropic.Good Mist.kit false false q427) (Tropic.Op.eqSub Mist.kit q11 q16) q440
     have q444 := Tropic.Step.prod_sign Mist.kit q29 q26 q30 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ V _)) (@And.left _ _ (@Mist.Abs.basic _ _ V Y))
     have q445 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.mul ℂ Complex.instField V (y * v) Y)
     have q448 := fun (q443 : Tropic.Good Mist.kit true true q2) => have q446 := (@Iff.mp (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q30) q445 q443 :);
       (Tropic.Step.prod_nz Mist.kit q29 q26 q30 (@Eq.refl ℝ q30) q334 q341 (Tropic.Step.sign_zero _ _ q444 q446) :)
     have q450 := fun (q1 : ¬(q2 = q3 ^ 3 ∧ q3 ^ 2 = q4 * q5 * q6)) => have q442 := (fun (q351 : Tropic.Good Mist.kit true false q352) => have q424 := (Tropic.Step.sign_zero _ _ q351 (Classical.byContradiction q423) :);
       have q425 := (@Iff.mpr _ (Tropic.Good Mist.kit false false q352) (Tropic.Op.eqSub Mist.kit q2 q7) q424 :); (q1 (And.intro q425 q441) :) :);
       (Tropic.Lin.finish Mist.kit q56 true q10 false (Tropic.Pack.spot (Nat.pow 143 2)) (@Tropic.spot_intro _ _ 2 _ 143 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 1)) 3)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 2)) (Tropic.Pack.spot (Nat.pow 143 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 3)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 143 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 1)) 2))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 5))
          (Tropic.Pack.spot (Nat.pow 143 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 7)))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 8)) (Tropic.Pack.spot
          (Nat.pow 143 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 7))))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 9)) (Tropic.Pack.spot
          (Nat.pow 143 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 11)))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 12)) (Tropic.Pack.spot
          (Nat.pow 143 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 11))))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 14)) (Tropic.Pack.spot (Nat.pow 143 13))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 143 4)))) 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 143 16)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 5)) 3))) (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 143 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 17)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 18)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 19)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 143 6)) 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 20)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 143 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 22)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 143 10)) 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 23))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 24)) (Tropic.Pack.spot (Nat.pow 143 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 25))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 26)) (Tropic.Pack.spot (Nat.pow 143 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 25)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 3))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 27)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 16)) (Tropic.Pack.spot (Nat.pow 143 19)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 28))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 29)) (Tropic.Pack.spot (Nat.pow 143 30))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 143 28)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 143 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 30)))) 2)))))) (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 143 8)) 3) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 143 12)) 3))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 14))) 3) (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 26))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 143 29))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q119 _ q350) 1 (@Tropic.checked _ q56 _ 143 rfl rfl)
          (Mist.Rule.bridge_sr q2 q7 false q442 q448) :)
     exact Classical.byContradiction q450)
  obtain ⟨b1,b2⟩ : V m ≤ r^2 * V t ∧ 1 ≤ r^3 * V t := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     let qq2 := DFunLike.coe V m
     let qq3 := r ^ 2
     let qq4 := DFunLike.coe V t
     let qq5 : ℝ := Tropic.Op.pow Mist.kit r 2
     let qq6 := Real.log qq5
     let qq7 : ℝ := Tropic.Op.add Mist.kit qq6 (Real.log qq4)
     let qq8 : ℝ := Tropic.Op.mul Mist.kit qq5 qq4
     let qq9 := Real.log qq8
     let qq10 : ℝ := Tropic.Op.sub Mist.kit qq7 qq9
     let qq11 : ℝ := Tropic.Op.sub Mist.kit (Real.log qq2) qq9
     let qq12 : ℝ := Tropic.Op.pow Mist.kit qq4 2
     let qq13 := DFunLike.coe V x
     let qq14 := Real.log qq13
     let qq15 := DFunLike.coe V u
     let qq16 := Real.log qq15
     let qq17 : ℝ := Tropic.Op.mul Mist.kit qq13 qq15
     let qq18 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit qq14 qq16) (Real.log qq17)
     let qq19 := DFunLike.coe V X
     let qq20 : ℝ := Tropic.Op.mul Mist.kit qq17 qq19
     let qq21 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq17) (Real.log qq19)) (Real.log qq20)
     let qq22 : ℝ := Tropic.Op.mul Mist.kit qq5 qq13
     let qq23 := Real.log qq22
     let qq24 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit qq6 qq14) qq23
     let qq25 : ℝ := Tropic.Step.one Mist.kit
     let qq26 : ℝ := Tropic.Op.mul Mist.kit qq5 qq19
     let qq27 := Real.log qq26
     let qq28 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit qq6 (Real.log qq19)) qq27
     let qq29 := DFunLike.coe V (m ^ 2 - x)
     let qq30 := Real.log qq29
     let qq31 := DFunLike.coe V (m ^ 2)
     let qq32 := Real.log qq31
     let qq33 : ℝ := Tropic.Op.sub Mist.kit qq30 qq32
     let qq34 : ℝ := Tropic.Op.pow Mist.kit qq2 2
     let qq35 : ℝ := Tropic.Op.pow Mist.kit r 3
     let qq36 : ℝ := Tropic.Op.mul Mist.kit qq35 qq4
     let qq37 := Real.log qq36
     let qq38 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq35) (Real.log qq4)) qq37
     let qq39 : ℝ := Tropic.Op.sub Mist.kit (Real.log qq25) qq37
     let qq40 : ℝ := Tropic.Op.mul Mist.kit qq5 qq15
     let qq41 := Real.log qq40
     let qq42 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit qq6 qq16) qq41
     let qq43 := DFunLike.coe V (m ^ 2 - x - u)
     let qq44 := Real.log qq43
     let qq45 : (Tropic.Basis Mist.kit) := { base := 93, env := Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => qq6) fun h => Real.log qq4)
                                               (Tropic.fork Mist.kit 2 (fun h => qq7) (Tropic.fork Mist.kit 3 (fun h => qq10) fun h => qq9))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => qq11) (Tropic.fork Mist.kit 6 (fun h =>
                                               Real.log qq2) fun h => Real.log qq12)) (Tropic.fork Mist.kit 8 (fun h => qq14) (Tropic.fork Mist.kit 9 (fun h => qq16) fun h => Tropic.Op.add Mist.kit qq14 qq16)))) (Tropic.fork Mist.kit 15
                                               (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => qq18) fun h => Real.log qq17) (Tropic.fork Mist.kit 13 (fun h => Real.log qq19) (Tropic.fork Mist.kit 14 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log qq17) (Real.log qq19)) fun h => qq21))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Real.log qq20) (Tropic.fork Mist.kit 17 (fun h =>
                                               Tropic.Op.add Mist.kit qq6 qq14) fun h => qq24)) (Tropic.fork Mist.kit 19 (fun h => qq23) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log qq25) qq23) fun h =>
                                               Real.log qq25))))) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit qq6 (Real.log qq19)) fun h => qq28)
       (Tropic.fork Mist.kit 24 (fun h => qq27) (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log qq25) qq27) fun h => Tropic.Op.sub Mist.kit qq30 qq16))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 27 (fun h => qq30)
       (Tropic.fork Mist.kit 28 (fun h => qq33) fun h => qq32)) (Tropic.fork Mist.kit 30 (fun h => Real.log qq34) (Tropic.fork Mist.kit 31 (fun h => Real.log r) fun h => Real.log qq35)))) (Tropic.fork Mist.kit 37 (Tropic.fork Mist.kit 34
       (Tropic.fork Mist.kit 33 (fun h => Tropic.Op.add Mist.kit (Real.log qq35) (Real.log qq4)) fun h => qq38) (Tropic.fork Mist.kit 35 (fun h => qq37) (Tropic.fork Mist.kit 36 (fun h => qq39) fun h => Tropic.Op.add Mist.kit qq6 qq16)))
       (Tropic.fork Mist.kit 40 (Tropic.fork Mist.kit 38 (fun h => qq42) (Tropic.fork Mist.kit 39 (fun h => qq41) fun h => Tropic.Op.sub Mist.kit (Real.log qq25) qq41)) (Tropic.fork Mist.kit 41 (fun h => Tropic.Op.sub Mist.kit qq32 qq14)
       (Tropic.fork Mist.kit 42 (fun h => qq44) fun h => Tropic.Op.sub Mist.kit qq44 qq30))))) }
     have qq46 := Tropic.spot_intro Mist.kit qq45 1 (Real.log qq4) 93 rfl rfl
     have qq47 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq45 0 qq6 93 rfl rfl) _ _ qq46 _ _ (Tropic.spot_intro Mist.kit qq45 2 qq7 93 rfl rfl) (@Eq.refl ℝ qq7)
     have qq48 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ qq47) 2
     have qq49 := Tropic.spot_intro Mist.kit qq45 3 qq10 93 rfl rfl
     have qq50 := Tropic.Lin.radd Mist.kit qq45 qq10 (Tropic.Pack.spot (Nat.pow 93 3)) qq49 qq9 (Tropic.Pack.spot (Nat.pow 93 4)) (Tropic.spot_intro Mist.kit qq45 4 qq9 93 rfl rfl) qq7 (Tropic.Pack.spot (Nat.pow 93 2))
       (Tropic.spot_intro Mist.kit qq45 2 qq7 93 rfl rfl) (Tropic.Op.subRow Mist.kit qq7 qq9)
     have qq51 := Tropic.Lin.rzTimes Mist.kit qq45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 3)) (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 2)))) qq50 2
     have qq52 := Tropic.spot_intro Mist.kit qq45 5 qq11 93 rfl rfl
     have qq53 := Tropic.spot_intro Mist.kit qq45 6 (Real.log qq2) 93 rfl rfl
     have qq54 := Tropic.Lin.radd _ _ _ _ qq52 _ _ (Tropic.spot_intro Mist.kit qq45 4 qq9 93 rfl rfl) _ _ qq53 (Tropic.Op.subRow Mist.kit (Real.log qq2) qq9)
     have qq55 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ qq54) 2
     have qq56 := Tropic.Lin.rzPlus _ _ _ qq55 _ (@Tropic.Lin.rzNeg _ qq45 _ (@Tropic.Lin.rscale _ qq45 _ _ (@Tropic.spot_intro _ qq45 7 _ 93 rfl rfl) _ _ qq46 1 2 (@Mist.Rule.log_pow qq4 2)))
     have qq57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq48 _ qq51) _ qq56
     have qq58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq45 _ (@Tropic.Lin.radd _ qq45 qq14 _ (@Tropic.spot_intro _ qq45 8 qq14 93 rfl rfl) qq16 _ (@Tropic.spot_intro _ qq45 9 qq16 93 rfl rfl) _ _
       (@Tropic.spot_intro _ qq45 10 _ 93 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ qq45 qq18 _ (@Tropic.spot_intro _ qq45 11 qq18 93 rfl rfl) _ _ (@Tropic.spot_intro _ qq45 12 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ qq45 10 _ 93 rfl rfl)
       (@Tropic.Op.subRow _ _ _))
     have qq59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq45 _ (@Tropic.Lin.radd _ qq45 _ _ (@Tropic.spot_intro _ qq45 12 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ qq45 13 _ 93 rfl rfl) _ _
       (@Tropic.spot_intro _ qq45 14 _ 93 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus _ qq45 _ (@Tropic.Lin.radd _ qq45 qq21 _ (@Tropic.spot_intro _ qq45 15 qq21 93 rfl rfl) _ _ (@Tropic.spot_intro _ qq45 16 _ 93 rfl rfl) _ _
       (@Tropic.spot_intro _ qq45 14 _ 93 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.req _ qq45 _ _ (@Tropic.spot_intro _ qq45 7 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ qq45 16 _ 93 rfl rfl) (@Mist.Rule.eq_log qq12 qq20 q)))
     have qq60 := Tropic.Lin.rzPlus _ _ _ qq57 _ (Tropic.Lin.rzPlus _ _ _ qq58 _ qq59)
     have qq61 := Tropic.spot_intro Mist.kit qq45 8 qq14 93 rfl rfl
     have qq62 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq45 0 qq6 93 rfl rfl) _ _ qq61 _ _ (@Tropic.spot_intro _ qq45 17 _ 93 rfl rfl) rfl
     have qq63 := Tropic.spot_intro Mist.kit qq45 18 qq24 93 rfl rfl
     have qq64 := Tropic.spot_intro Mist.kit qq45 19 qq23 93 rfl rfl
     have qq65 := Tropic.spot_intro Mist.kit qq45 17 (Tropic.Op.add Mist.kit qq6 qq14) 93 rfl rfl
     have qq66 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit qq6 qq14) qq23
     have qq67 := Tropic.Lin.radd _ _ _ _ qq63 _ _ qq64 _ _ qq65 qq66
     have qq68 := Tropic.Lin.rzPlus _ _ _ qq62 _ (Tropic.Lin.rzNeg _ _ _ qq67)
     have qq69 := Tropic.spot_intro Mist.kit qq45 13 (Real.log qq19) 93 rfl rfl
     have qq70 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq45 0 qq6 93 rfl rfl) _ _ qq69 _ _ (@Tropic.spot_intro _ qq45 22 _ 93 rfl rfl) rfl
     have qq71 := Tropic.spot_intro Mist.kit qq45 23 qq28 93 rfl rfl
     have qq72 := Tropic.spot_intro Mist.kit qq45 24 qq27 93 rfl rfl
     have qq73 := Tropic.spot_intro Mist.kit qq45 22 (Tropic.Op.add Mist.kit qq6 (Real.log qq19)) 93 rfl rfl
     have qq74 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit qq6 (Real.log qq19)) qq27
     have qq75 := Tropic.Lin.radd _ _ _ _ qq71 _ _ qq72 _ _ qq73 qq74
     have qq76 := Tropic.Lin.rzPlus _ _ _ qq70 _ (Tropic.Lin.rzNeg _ _ _ qq75)
     have qq77 := Tropic.spot_intro Mist.kit qq45 21 (Real.log qq25) 93 rfl rfl
     have qq78 := Tropic.spot_intro Mist.kit qq45 20 (Tropic.Op.sub Mist.kit (Real.log qq25) qq23) 93 rfl rfl
     have qq79 := Tropic.Lin.radd _ _ _ _ qq78 _ _ qq64 _ _ qq77 (Tropic.Op.subRow Mist.kit (Real.log qq25) qq23)
     have qq80 := Tropic.Lin.rzPlus _ _ _ qq68 _ (Tropic.Lin.rzPlus _ _ _ qq79 _ qq76)
     have qq81 := Tropic.spot_intro Mist.kit qq45 30 (Real.log qq34) 93 rfl rfl
     have qq82 := Tropic.Lin.rscale _ _ _ _ qq81 _ _ qq53 _ _ (Mist.Rule.log_pow qq2 2)
     have qq83 := Tropic.spot_intro Mist.kit qq45 29 qq32 93 rfl rfl
     have qq84 := Mist.Rule.eq_log _ _ (@Mist.Abs.pow ℂ Complex.instField V m 2)
     have qq85 := Tropic.Lin.rzPlus _ _ _ qq82 _ (Tropic.Lin.req _ _ _ _ qq83 _ _ qq81 qq84)
     have qq86 := Tropic.spot_intro Mist.kit qq45 28 qq33 93 rfl rfl
     have qq87 := Tropic.spot_intro Mist.kit qq45 27 qq30 93 rfl rfl
     have qq88 := Tropic.Lin.radd Mist.kit qq45 qq33 (Tropic.Pack.spot (Nat.pow 93 28)) qq86 qq32 (Tropic.Pack.spot (Nat.pow 93 29)) qq83 qq30 (Tropic.Pack.spot (Nat.pow 93 27)) qq87 (Tropic.Op.subRow Mist.kit qq30 qq32)
     have qq89 := Tropic.Lin.rzNeg Mist.kit qq45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 28)) (Tropic.Pack.spot (Nat.pow 93 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 27)))) qq88
     have qq90 := Tropic.spot_intro Mist.kit qq45 25 (Tropic.Op.sub Mist.kit (Real.log qq25) qq27) 93 rfl rfl
     have qq91 := Tropic.Lin.radd _ _ _ _ qq90 _ _ qq72 _ _ qq77 (Tropic.Op.subRow Mist.kit (Real.log qq25) qq27)
     have qq92 := Tropic.spot_intro Mist.kit qq45 9 qq16 93 rfl rfl
     have qq93 := Tropic.spot_intro Mist.kit qq45 26 (Tropic.Op.sub Mist.kit qq30 qq16) 93 rfl rfl
     have qq94 := Tropic.Lin.radd _ _ _ _ qq93 _ _ qq92 _ _ qq87 (Tropic.Op.subRow Mist.kit qq30 qq16)
     have qq95 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq91 _ qq94) _ (Tropic.Lin.rzPlus _ _ _ qq89 _ qq85)
     have qq96 := Tropic.Lin.rzPlus _ _ _ qq60 _ (Tropic.Lin.rzPlus _ _ _ qq80 _ qq95)
     have qq99 := @Iff.mp (1 ≤ qq3 * qq13) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq25 qq22)) (Tropic.Op.leSub Mist.kit qq25 qq22) hx
     have qq101 := fun (qq97 : Tropic.Good Mist.kit false false qq5) => have qq98 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero Mist.kit qq5 true qq97) (@And.left _ _ (@Mist.Abs.basic _ _ V x)) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn qq25 qq22 true qq99 qq98) :)
     have qq106 := fun (qq103 : Tropic.Good Mist.kit false false qq13) => have qq104 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit r qq5 1 rfl) (Tropic.Step.of_zero Mist.kit qq13 true qq103) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn qq25 qq22 true qq99 qq104) :)
     have qq109 := @Iff.mp (1 ≤ qq3 * qq15) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq25 qq40)) (Tropic.Op.leSub Mist.kit qq25 qq40) hu
     have qq111 := fun (qq107 : Tropic.Good Mist.kit false false qq15) => have qq108 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit r qq5 1 rfl) (Tropic.Step.of_zero Mist.kit qq15 true qq107) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn qq25 qq40 true qq109 qq108) :)
     have qq112 := Tropic.Step.prod_nz Mist.kit qq13 qq15 qq17 rfl qq106 qq111
     have qq115 := @Iff.mp (1 ≤ qq3 * qq19) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq25 qq26)) (Tropic.Op.leSub Mist.kit qq25 qq26) hX
     have qq117 := fun (qq113 : Tropic.Good Mist.kit false false qq19) => have qq114 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit r qq5 1 rfl) (Tropic.Step.of_zero Mist.kit qq19 true qq113) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn qq25 qq26 true qq115 qq114) :)
     have qq118 := Tropic.Step.prod_sign Mist.kit qq13 qq15 qq17 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ V x)) (@And.left _ _ (@Mist.Abs.basic _ _ V u))
     have qq119 := Mist.Rule.eq_sign _ _ false (@congrArg _ ℝ _ _ (DFunLike.coe V) (Chord.sum h))
     have qq120 := @Iff.mpr (Tropic.Good Mist.kit true false qq19) (Tropic.Good Mist.kit true false qq43) qq119 (@And.left _ _ (@Mist.Abs.basic _ _ V _))
     have qq121 := Tropic.Step.prod_sign _ _ _ _ rfl false _ qq118 qq120
     have qq122 := Tropic.Step.pow_zero_link Mist.kit qq4 qq12 1 rfl
     have qq126 := fun (qq102 : Tropic.Good Mist.kit false false qq4) => have qq123 := (@Iff.mpr (Tropic.Good Mist.kit false false qq12) (Tropic.Good Mist.kit false false qq4) qq122 qq102 :); have qq124 := (@Iff.mp
       (Tropic.Good Mist.kit true true qq12) (Tropic.Good Mist.kit true true qq20) (Mist.Rule.eq_sign _ _ true q) (Tropic.Step.of_zero Mist.kit qq12 true qq123) :);
       (Tropic.Step.prod_nz Mist.kit qq17 qq19 qq20 (@Eq.refl ℝ qq20) qq112 qq117 (Tropic.Step.sign_zero _ _ qq121 qq124) :)
     have qq127 := Tropic.Step.prod_nz Mist.kit qq5 qq4 qq8 (@Eq.refl ℝ qq8) qq101 qq126
     have qq128 := Tropic.Step.of_zero Mist.kit qq10 true (Mist.Rule.log_mul _ _ _ rfl qq127)
     have qq129 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 3))) (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ qq49 qq128) 2
     have qq130 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq11 _ qq96) _ qq129
     have qq131 := Tropic.Step.of_zero Mist.kit (Real.log qq25) false Real.log_one
     have qq132 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 93 21)) (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ qq77 qq131) 2
     have qq133 := Tropic.spot_intro Mist.kit qq45 11 qq18 93 rfl rfl
     have qq134 := Tropic.Step.of_zero Mist.kit qq18 true (Mist.Rule.log_mul _ _ _ rfl qq112)
     have qq135 := Tropic.Lin.ofGood Mist.kit qq45 true qq11 true qq18 (Tropic.Pack.spot (Nat.pow 93 11)) qq133 qq134
     have qq136 := Tropic.spot_intro Mist.kit qq45 15 qq21 93 rfl rfl
     have qq137 := Tropic.Step.prod_nz Mist.kit qq17 qq19 qq20 (@Eq.refl ℝ qq20) qq112 qq117
     have qq138 := @Tropic.Step.of_zero.{0} Mist.kit qq21 true (Mist.Rule.log_mul _ _ _ (@Eq.refl ℝ qq20) qq137)
     have qq139 := Tropic.Lin.ofGood Mist.kit qq45 true qq11 true qq21 (Tropic.Pack.spot (Nat.pow 93 15)) qq136 qq138
     have qq140 := Tropic.Lin.plus Mist.kit qq45 true qq11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 11))) qq135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 15))) qq139
     have qq141 := Tropic.Lin.plus _ _ _ _ _ qq130 _ (Tropic.Lin.plus _ _ _ _ _ qq132 _ qq140)
     have qq142 := Tropic.Step.prod_nz Mist.kit qq5 qq13 qq22 (@Eq.refl ℝ qq22) qq101 qq106
     have qq143 := Tropic.Step.of_zero Mist.kit qq24 false (Mist.Rule.log_mul _ _ _ rfl qq142)
     have qq144 := Tropic.Lin.ofGood Mist.kit qq45 true qq11 false qq24 (Tropic.Pack.spot (Nat.pow 93 18)) qq63 qq143
     have qq145 := Tropic.Step.prod_nz Mist.kit qq5 qq19 qq26 (@Eq.refl ℝ qq26) qq101 qq117
     have qq146 := Tropic.Step.of_zero Mist.kit qq28 false (Mist.Rule.log_mul _ _ _ rfl qq145)
     have qq147 := Tropic.Lin.ofGood Mist.kit qq45 true qq11 false qq28 (Tropic.Pack.spot (Nat.pow 93 23)) qq71 qq146
     have qq148 := Mist.Rule.bridge_lr qq25 qq22 false qq99 (Tropic.Step.pos_one Mist.kit)
     have qq149 := Tropic.Lin.ofGood _ _ true qq11 true _ _ qq78 qq148
     have qq150 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 20))) qq149 (Tropic.Pack.spot (Nat.pow 93 23)) qq147
     have qq151 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 93 18)) qq144 _ qq150
     have qq153 := Tropic.spot_intro Mist.kit qq45 42 qq44 93 rfl rfl
     have qq154 := Mist.Rule.eq_log _ _ (@congrArg _ ℝ _ _ (DFunLike.coe V) (Chord.sum h))
     have qq155 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.req _ _ _ _ qq69 _ _ qq153 qq154) _ (@Tropic.Lin.rzNeg _ qq45 _ (@Tropic.Lin.rscale _ qq45 _ _ (@Tropic.spot_intro _ qq45 7 _ 93 rfl rfl) _ _ qq46 1 2 (@Mist.Rule.log_pow qq4 2)))
     have qq156 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq48 _ qq51) _ (Tropic.Lin.rzPlus _ _ _ qq55 _ qq155)
     have qq157 := Tropic.Lin.rzPlus _ _ _ qq156 _ (Tropic.Lin.rzPlus _ _ _ qq58 _ qq59)
     have qq158 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq45 0 qq6 93 rfl rfl) _ _ qq92 _ _ (@Tropic.spot_intro _ qq45 37 _ 93 rfl rfl) rfl
     have qq159 := Tropic.spot_intro Mist.kit qq45 38 qq42 93 rfl rfl
     have qq160 := Tropic.spot_intro Mist.kit qq45 39 qq41 93 rfl rfl
     have qq161 := Tropic.spot_intro Mist.kit qq45 37 (Tropic.Op.add Mist.kit qq6 qq16) 93 rfl rfl
     have qq162 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit qq6 qq16) qq41
     have qq163 := Tropic.Lin.radd _ _ _ _ qq159 _ _ qq160 _ _ qq161 qq162
     have qq164 := Tropic.Lin.rzPlus _ _ _ qq158 _ (Tropic.Lin.rzNeg _ _ _ qq163)
     have qq165 := Tropic.Lin.rzPlus _ _ _ qq68 _ (Tropic.Lin.rzPlus _ _ _ qq79 _ qq164)
     have qq166 := Tropic.spot_intro Mist.kit qq45 40 (Tropic.Op.sub Mist.kit (Real.log qq25) qq41) 93 rfl rfl
     have qq167 := Tropic.Lin.radd _ _ _ _ qq166 _ _ qq160 _ _ qq77 (Tropic.Op.subRow Mist.kit (Real.log qq25) qq41)
     have qq168 := Tropic.spot_intro Mist.kit qq45 43 (Tropic.Op.sub Mist.kit qq44 qq30) 93 rfl rfl
     have qq169 := Tropic.Lin.radd _ _ _ _ qq168 _ _ qq87 _ _ qq153 (Tropic.Op.subRow Mist.kit qq44 qq30)
     have qq170 := Tropic.Lin.rzPlus _ _ _ qq167 _ (Tropic.Lin.rzNeg _ _ _ qq169)
     have qq171 := Tropic.Lin.rzPlus _ _ _ qq170 _ (Tropic.Lin.rzPlus _ _ _ qq89 _ qq85)
     have qq172 := Tropic.Lin.rzPlus _ _ _ qq157 _ (Tropic.Lin.rzPlus _ _ _ qq165 _ qq171)
     have qq173 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq11 _ qq172) _ qq129
     have qq174 := Tropic.Lin.plus _ _ _ _ _ qq173 _ (Tropic.Lin.plus _ _ _ _ _ qq132 _ qq140)
     have qq175 := Tropic.Step.prod_nz Mist.kit qq5 qq15 qq40 (@Eq.refl ℝ qq40) qq101 qq111
     have qq176 := Tropic.Step.of_zero Mist.kit qq42 false (Mist.Rule.log_mul _ _ _ rfl qq175)
     have qq177 := Tropic.Lin.ofGood Mist.kit qq45 true qq11 false qq42 (Tropic.Pack.spot (Nat.pow 93 38)) qq159 qq176
     have qq178 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 20))) qq149 (Tropic.Pack.spot (Nat.pow 93 38)) qq177
     have qq179 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 93 18)) qq144 _ qq178
     have qq183 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq75) _ qq91
     have qq184 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ qq45 41 _ 93 rfl rfl) _ _ qq61 _ _ qq83 (Tropic.Op.subRow Mist.kit qq32 qq14)
     have qq185 := Tropic.Lin.rzPlus _ _ _ qq183 _ (Tropic.Lin.rzPlus _ _ _ qq184 _ qq85)
     have qq186 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ qq45 _ qq164 _ (@Tropic.Lin.rzPlus _ qq45 _ qq167 _ qq70)) _ qq185
     have qq187 := Tropic.Lin.ofZero _ _ true qq11 _ (Tropic.Lin.rzPlus _ _ _ qq60 _ qq186)
     have qq188 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq187 _ qq129) _ (Tropic.Lin.plus _ _ _ _ _ qq132 _ qq140)
     have qq189 := Mist.Rule.bridge_lr qq25 qq40 false qq109 (Tropic.Step.pos_one Mist.kit)
     have qq190 := Tropic.Lin.ofGood _ _ true qq11 true _ _ qq166 qq189
     have qq191 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 93 38)) qq177 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 40))) qq190
     let qq194 : ℝ := Tropic.Op.sub Mist.kit qq2 qq8
     let qq196 : ℝ := Tropic.Op.sub Mist.kit qq25 qq36
     have qq203 := fun (qq198 : Tropic.Good Mist.kit false false qq35) => have qq199 := (@Iff.mp (Tropic.Good Mist.kit false false qq35) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r qq35 2 rfl) qq198 :);
       have qq200 := (@Iff.mpr (Tropic.Good Mist.kit false false qq5) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r qq5 1 rfl) qq199 :); have qq201 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false
       (Tropic.Step.of_zero Mist.kit qq5 true qq200) (@And.left _ _ (@Mist.Abs.basic _ _ V x)) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn qq25 qq22 true qq99 qq201) :)
     have qq204 := Iff.mpr (Tropic.Step.pow_odd Mist.kit r qq35 1 rfl false) hr0
     have qq205 := And.left (@Mist.Abs.basic ℂ Complex.instField V t)
     have qq206 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ qq36) _ false qq204 qq205
     have qq208 := fun (qq197 : Tropic.Good Mist.kit true true qq36) => Tropic.Step.prod_nz Mist.kit qq35 qq4 qq36 (@Eq.refl ℝ qq36) qq203 qq126 (Tropic.Step.sign_zero _ _ qq206 qq197)
     have qq210 := Tropic.spot_intro Mist.kit qq45 36 qq39 93 rfl rfl
     have qq211 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ qq45 _ (@Tropic.Lin.rscale _ qq45 qq6 _ (Tropic.spot_intro Mist.kit qq45 0 qq6 93 rfl rfl) _ _ (@Tropic.spot_intro _ qq45 31 _ 93 rfl rfl) 1 2 (@Mist.Rule.log_pow r 2))) 3
     have qq212 := Tropic.Lin.rzPlus _ _ _ qq211 _ (@Tropic.Lin.rzTimes _ qq45 _ (@Tropic.Lin.rscale _ qq45 _ _ (@Tropic.spot_intro _ qq45 32 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ qq45 31 _ 93 rfl rfl) 1 3 (@Mist.Rule.log_pow r 3)) 2)
     have qq213 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ qq45 _ (@Tropic.Lin.radd _ qq45 _ _ (@Tropic.spot_intro _ qq45 32 _ 93 rfl rfl) _ _ qq46 _ _ (@Tropic.spot_intro _ qq45 33 _ 93 rfl rfl) rfl)) 2
     have qq214 := Tropic.spot_intro Mist.kit qq45 35 qq37 93 rfl rfl
     have qq215 := Tropic.Lin.radd Mist.kit qq45 qq39 (Tropic.Pack.spot (Nat.pow 93 36)) qq210 qq37 (Tropic.Pack.spot (Nat.pow 93 35)) qq214 (Real.log qq25) (Tropic.Pack.spot (Nat.pow 93 21)) qq77 (Tropic.Op.subRow Mist.kit
       (Real.log qq25) qq37)
     have qq216 := Tropic.Lin.rzNeg Mist.kit qq45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 36)) (Tropic.Pack.spot (Nat.pow 93 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 21)))) qq215
     have qq217 := Tropic.spot_intro Mist.kit qq45 34 qq38 93 rfl rfl
     have qq218 := Tropic.spot_intro Mist.kit qq45 33 (Tropic.Op.add Mist.kit (Real.log qq35) (Real.log qq4)) 93 rfl rfl
     have qq219 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log qq35) (Real.log qq4)) qq37
     have qq220 := Tropic.Lin.radd _ _ _ _ qq217 _ _ qq214 _ _ qq218 qq219
     have qq221 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ qq220 2) _ (Tropic.Lin.rzTimes _ _ _ qq216 2)
     have qq222 := Tropic.Lin.rzPlus _ _ _ qq212 _ (Tropic.Lin.rzPlus _ _ _ qq213 _ qq221)
     have qq223 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq45 _ (@Tropic.Lin.rscale _ qq45 _ _ (@Tropic.spot_intro _ qq45 7 _ 93 rfl rfl) _ _ qq46 1 2 (@Mist.Rule.log_pow qq4 2))) _ (@Tropic.Lin.rzNeg _ qq45 _
       (@Tropic.Lin.radd _ qq45 qq14 _ qq61 qq16 _ qq92 _ _ (@Tropic.spot_intro _ qq45 10 _ 93 rfl rfl) rfl))
     have qq224 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq45 _ (@Tropic.Lin.radd _ qq45 _ _ (@Tropic.spot_intro _ qq45 12 _ 93 rfl rfl) _ _ qq69 _ _ (@Tropic.spot_intro _ qq45 14 _ 93 rfl rfl) rfl)) _
       (@Tropic.Lin.radd _ qq45 qq21 _ qq136 _ _ (@Tropic.spot_intro _ qq45 16 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ qq45 14 _ 93 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have qq225 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ qq45 qq18 _ qq133 _ _ (@Tropic.spot_intro _ qq45 12 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ qq45 10 _ 93 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ qq224
     have qq226 := Tropic.Lin.rzPlus _ _ _ qq222 _ (Tropic.Lin.rzPlus _ _ _ qq223 _ qq225)
     have qq227 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ qq45 _ (@Tropic.Lin.req _ qq45 _ _ (@Tropic.spot_intro _ qq45 7 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ qq45 16 _ 93 rfl rfl) (@Mist.Rule.eq_log qq12 qq20 q)) _ qq62) _
       (@Tropic.Lin.rzPlus _ qq45 _ (Tropic.Lin.rzNeg _ _ _ qq67) _ (@Tropic.Lin.rzPlus _ qq45 _ qq79 _ qq158))
     have qq228 := Tropic.Lin.rzPlus _ _ _ qq227 _ (@Tropic.Lin.rzPlus _ qq45 _ (@Tropic.Lin.rzPlus _ qq45 _ (Tropic.Lin.rzNeg _ _ _ qq163) _ qq167) _ (@Tropic.Lin.rzPlus _ qq45 _ qq70 _ qq183))
     have qq229 := Tropic.Lin.ofZero _ _ true qq39 _ (Tropic.Lin.rzPlus _ _ _ qq226 _ qq228)
     have qq230 := Tropic.Step.prod_nz Mist.kit qq35 qq4 qq36 (@Eq.refl ℝ qq36) qq203 qq126
     have qq231 := Tropic.Step.of_zero Mist.kit qq38 true (Mist.Rule.log_mul _ _ _ rfl qq230)
     have qq232 := Tropic.Lin.ofGood Mist.kit qq45 true qq39 true qq38 (Tropic.Pack.spot (Nat.pow 93 34)) qq217 qq231
     have qq233 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 34))) qq232 2
     have qq234 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 11))) (Tropic.Lin.ofGood _ _ _ qq39 _ _ _ qq133 qq134) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 15)))
       (Tropic.Lin.ofGood _ _ _ qq39 _ _ _ qq136 qq138)
     have qq235 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 93 21)) (Tropic.Lin.ofGood _ _ _ qq39 _ _ _ qq77 qq131) _ qq234
     have qq236 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq229 _ qq233) _ qq235
     have qq237 := Mist.Rule.bridge_lr qq25 qq26 false qq115 (Tropic.Step.pos_one Mist.kit)
     have qq238 := Tropic.Lin.ofGood _ _ true qq39 true _ _ qq90 qq237
     have qq239 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 93 23)) (Tropic.Lin.ofGood _ _ _ qq39 _ _ _ qq71 qq146) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 25))) qq238
     have qq240 := Tropic.Lin.ofGood _ _ true qq39 true _ _ qq166 qq189
     have qq241 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 40))) qq240 _ qq239
     have qq242 := Tropic.Lin.ofGood _ _ true qq39 true _ _ qq78 qq148
     have qq243 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 20))) qq242 (Tropic.Pack.spot (Nat.pow 93 38)) (Tropic.Lin.ofGood _ _ _ qq39 _ _ _ qq159 qq176)
     have qq244 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 93 18)) (Tropic.Lin.ofGood _ _ _ qq39 _ _ _ qq63 qq143) _ qq243
     have qq245 := Tropic.Lin.plus _ _ _ _ _ qq236 _ (Tropic.Lin.plus _ _ _ _ _ qq244 _ qq241)
     have qq247 := fun (qq209 : ¬Tropic.Good Mist.kit true true qq39) => Tropic.Lin.finish Mist.kit qq45 true qq39 true (Tropic.Pack.spot (Nat.pow 93 36)) qq210 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 93 31)) 2)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 32)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 31)) 3))) 2)) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 32)) (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 33))))) 2) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 34)) (Tropic.Pack.spot (Nat.pow 93 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 33)))) 2) (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 36)) (Tropic.Pack.spot (Nat.pow 93 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 21))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 93 8)) (Tropic.Pack.spot (Nat.pow 93 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 11)) (Tropic.Pack.spot (Nat.pow 93 12)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 12)) (Tropic.Pack.spot (Nat.pow 93 13))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 93 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 15)) (Tropic.Pack.spot (Nat.pow 93 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 14)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.spot (Nat.pow 93 8)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 18)) (Tropic.Pack.spot (Nat.pow 93 19))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 93 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 20)) (Tropic.Pack.spot (Nat.pow 93 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 21))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.spot (Nat.pow 93 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 37))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 38)) (Tropic.Pack.spot (Nat.pow 93 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 37))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 40))
       (Tropic.Pack.spot (Nat.pow 93 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.spot (Nat.pow 93 13))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 93 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 23)) (Tropic.Pack.spot (Nat.pow 93 24))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 93 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 25)) (Tropic.Pack.spot (Nat.pow 93 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 21))))))))) (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 93 34))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 21)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 15))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 18)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 20))) (Tropic.Pack.spot (Nat.pow 93 38)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 93 40))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 25))))))) qq245 1 (@Tropic.checked _ qq45 _ 93 rfl rfl) qq209
     have qq249 := fun (qq195 : ¬Tropic.Good Mist.kit true true qq196) => Mist.Rule.bridge_s _ _ false qq195 qq208 (Classical.byContradiction qq247)
     have qq250 := @Iff.mpr (1 ≤ r ^ 3 * qq4 :) (Tropic.Good Mist.kit true true qq196) (Tropic.Op.leSub Mist.kit qq25 qq36) (Classical.byContradiction qq249)
     have qq253 := Tropic.Step.prod_sign _ _ _ _ rfl false false (Tropic.Step.pow_even Mist.kit r qq5 1 rfl) qq205
     have qq254 := Tropic.Step.pow_zero_link Mist.kit qq2 qq34 1 rfl
     have qq255 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.pow ℂ Complex.instField V m 2)
     have qq263 := Tropic.Lin.ofGood _ _ true qq11 true _ _ qq90 qq237
     have qq269 := fun (qq267 : Tropic.Good Mist.kit true true qq8) => Tropic.Step.prod_nz Mist.kit qq5 qq4 qq8 (@Eq.refl ℝ qq8) qq101 qq126 (Tropic.Step.sign_zero _ _ qq253 qq267)
     have qq290 := fun (qq1 : (¬(qq2 ≤ qq3 * qq4 ∧ 1 ≤ r ^ 3 * qq4) :)) => have qq252 := (fun (qq193 : Tropic.Good Mist.kit true true qq194) => have qq251 := (@Iff.mpr _ (Tropic.Good Mist.kit true true qq194)
       (Tropic.Op.leSub Mist.kit qq2 qq8) qq193 :); (qq1 (And.intro qq251 qq250) :) :); have qq260 := (fun (qq192 : Tropic.Good Mist.kit true true qq31) => have qq256 := (@Iff.mp (Tropic.Good Mist.kit true true qq31)
       (Tropic.Good Mist.kit true true qq34) qq255 qq192 :); have qq257 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit qq2 qq34 1 rfl) qq256 :); have qq258 := (@Iff.mp (Tropic.Good Mist.kit false false qq34)
       (Tropic.Good Mist.kit false false qq2) qq254 qq257 :); (Mist.Rule.bridge_pn qq2 qq8 false qq252 qq253 (Tropic.Step.of_zero Mist.kit qq2 true qq258) :) :); have qq271 := (fun (qq182 : qq31 ≤ DFunLike.coe V x) =>
       have qq261 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq31 qq13)) (Tropic.Op.leSub Mist.kit qq31 qq13) qq182 :); have qq262 := (Tropic.Lin.ofGood _ _ true qq11 true _ _
       (@Tropic.spot_intro _ qq45 41 _ 93 rfl rfl) (Mist.Rule.bridge_lr qq31 qq13 false qq261 qq260) :); have qq264 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 25))) qq263 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 93 41))) qq262 :); have qq265 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 93 23)) qq147 _ qq264 :); have qq266 := (Tropic.Lin.plus _ _ _ _ _ qq188 _ (Tropic.Lin.plus _ _ _ _ _ qq191 _ qq265) :);
       (Tropic.Lin.finish Mist.kit qq45 true qq11 true (Tropic.Pack.spot (Nat.pow 93 5)) qq52 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 2))))) 2) (Tropic.Pack.times (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 3)) (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 2)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 5)) (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 93 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 1)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 8))
       (Tropic.Pack.spot (Nat.pow 93 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 11)) (Tropic.Pack.spot (Nat.pow 93 12))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 93 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 12)) (Tropic.Pack.spot (Nat.pow 93 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 14)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 15)) (Tropic.Pack.spot (Nat.pow 93 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 7))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 16)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.spot (Nat.pow 93 9)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 37)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 38)) (Tropic.Pack.spot (Nat.pow 93 39))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 93 37)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 40)) (Tropic.Pack.spot (Nat.pow 93 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 21)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.spot (Nat.pow 93 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 22)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 23)) (Tropic.Pack.spot (Nat.pow 93 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 25)) (Tropic.Pack.spot
       (Nat.pow 93 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 41)) (Tropic.Pack.spot (Nat.pow 93 8))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 93 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 30)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 6)) 2))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 93 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 30))))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 3))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 21)) 2)
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 38)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 93 40)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 23)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 41))))))) qq266 1
       (@Tropic.checked _ qq45 _ 93 rfl rfl) (Mist.Rule.bridge_s qq2 qq8 false qq252 qq269) :) :); have qq272 := (Tropic.Op.orElim _ _ (@And.right _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ V _ x qqi1))) qq271 :); have qq273 := (@Iff.mp _
       (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit qq29 qq31)) (Tropic.Op.eqSub Mist.kit qq29 qq31) qq272 :); have qq274 := (Mist.Rule.bridge_np qq29 qq31 false (Tropic.Step.of_zero _ _ false qq273) qq260 :);
       have qq277 := (Tropic.Step.of_zero Mist.kit qq33 false (Mist.Rule.bridge_eq _ _ qq273) :); have qq278 := (Tropic.Lin.ofGood Mist.kit qq45 true qq11 false qq33 (Tropic.Pack.spot (Nat.pow 93 28)) qq86 qq277 :); have qq283 := (fun
       (qq152 : ¬qq29 ≤ DFunLike.coe V u) => have qq180 := (Tropic.Op.orElim _ _ (@And.right _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ V _ u qqi1))) qq152 :); have qq181 := (@Iff.mp _ (Tropic.Good Mist.kit false false
       (Tropic.Op.sub Mist.kit qq43 qq29)) (Tropic.Op.eqSub Mist.kit qq43 qq29) qq180 :); have qq275 := (Mist.Rule.bridge_l qq43 qq29 false (Tropic.Step.of_zero _ _ false qq181) qq274 :);
       have qq276 := (Tropic.Lin.ofGood _ _ true qq11 false _ _ qq168 qq275 :); have qq279 := (Tropic.Lin.plus Mist.kit qq45 true qq11 (Tropic.Pack.spot (Nat.pow 93 43)) qq276 (Tropic.Pack.spot (Nat.pow 93 28)) qq278 :);
       have qq280 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 40))) qq190 _ qq279 :); have qq281 := (Tropic.Lin.plus _ _ _ _ _ qq174 _ (Tropic.Lin.plus _ _ _ _ _ qq179 _ qq280) :);
       (Tropic.Lin.finish Mist.kit qq45 true qq11 true (Tropic.Pack.spot (Nat.pow 93 5)) qq52 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 2))))) 2) (Tropic.Pack.times (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 3)) (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 2)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 5)) (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 13)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 93 42)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 1)) 2))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 8)) (Tropic.Pack.spot (Nat.pow 93 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 93 11)) (Tropic.Pack.spot (Nat.pow 93 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 12))
       (Tropic.Pack.spot (Nat.pow 93 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 15)) (Tropic.Pack.spot (Nat.pow 93 16)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 16)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.spot (Nat.pow 93 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 93 18)) (Tropic.Pack.spot (Nat.pow 93 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 20)) (Tropic.Pack.spot
       (Nat.pow 93 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.spot (Nat.pow 93 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 93 37)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 38)) (Tropic.Pack.spot (Nat.pow 93 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 37)))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 40)) (Tropic.Pack.spot (Nat.pow 93 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 93 43)) (Tropic.Pack.spot (Nat.pow 93 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 42)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 93 28)) (Tropic.Pack.spot (Nat.pow 93 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 30)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 6)) 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 30))))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 93 3))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 21)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 15))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 18)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 20))) (Tropic.Pack.spot (Nat.pow 93 38)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 93 40))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 43)) (Tropic.Pack.spot (Nat.pow 93 28)))))) qq281 1 (@Tropic.checked _ qq45 _ 93 rfl rfl) (Mist.Rule.bridge_s qq2 qq8 false qq252 qq269) :) :);
       have qq284 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq29 qq15)) (Tropic.Op.leSub Mist.kit qq29 qq15) (Classical.byContradiction qq283) :); have qq285 := (Tropic.Lin.ofGood _ _ true qq11 true _ _ qq93
       (Mist.Rule.bridge_lr qq29 qq15 false qq284 qq274) :); have qq286 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 26))) qq285 (Tropic.Pack.spot (Nat.pow 93 28)) qq278 :);
       have qq287 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 25))) qq263 _ qq286 :); have qq288 := (Tropic.Lin.plus _ _ _ _ _ qq141 _ (Tropic.Lin.plus _ _ _ _ _ qq151 _ qq287) :);
       (Tropic.Lin.finish Mist.kit qq45 true qq11 true (Tropic.Pack.spot (Nat.pow 93 5)) (@Tropic.spot_intro _ _ 5 _ 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 2))))) 2)
          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 3)) (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 2)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 5)) (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 1)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 93 8)) (Tropic.Pack.spot (Nat.pow 93 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 11)) (Tropic.Pack.spot
          (Nat.pow 93 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 12)) (Tropic.Pack.spot (Nat.pow 93 13)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 15)) (Tropic.Pack.spot (Nat.pow 93 16))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 93 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 16)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.spot (Nat.pow 93 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 18)) (Tropic.Pack.spot
          (Nat.pow 93 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 20)) (Tropic.Pack.spot (Nat.pow 93 19))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 93 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.spot (Nat.pow 93 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 22))))
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 23)) (Tropic.Pack.spot (Nat.pow 93 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 22)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 25)) (Tropic.Pack.spot (Nat.pow 93 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 93 26)) (Tropic.Pack.spot (Nat.pow 93 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 27))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 28))
          (Tropic.Pack.spot (Nat.pow 93 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 30)) 1) (Tropic.Pack.swap (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 93 6)) 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 30))))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 3))) 2))
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 21)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 15)))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 18)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 20))) (Tropic.Pack.spot (Nat.pow 93 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 93 25))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 26))) (Tropic.Pack.spot (Nat.pow 93 28)))))) qq288 1 (@Tropic.checked _ qq45 _ 93 rfl rfl) (Mist.Rule.bridge_s qq2 qq8 false qq252 qq269) :)
     exact Classical.byContradiction qq290)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1
   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq3 := 2 * Int.cast a * m
   let qq4 := qq3 * t
   have qq5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let qq6 := 3 * Int.cast b * m ^ 2
   let qq7 := qq4 - qq6
   let qq8 := -qq7
   let qq9 := y * v
   let qq10 := DFunLike.coe V (qq8 / (qq9 * Y))
   let qq11 := Tropic.Op.pow Mist.kit r 5
   let qq12 := Real.log qq10
   let qq13 := Tropic.Op.sub Mist.kit qq12 (Real.log qq11)
   let qq14 := DFunLike.coe V t
   let qq15 := Tropic.Op.pow Mist.kit qq14 3
   let qq16 := Real.log qq14
   let qq17 := DFunLike.coe V (qq9 * Y)
   let qq18 := Tropic.Op.pow Mist.kit r 2
   let qq19 := Tropic.Op.mul Mist.kit qq18 qq14
   let qq20 := Real.log qq19
   let qq21 := DFunLike.coe V m
   let qq22 := Real.log qq21
   let qq23 := Tropic.Op.pow Mist.kit r 3
   let qq24 := Tropic.Op.mul Mist.kit qq23 qq14
   let qq25 := Real.log qq24
   let qq26 := Tropic.Step.one Mist.kit
   let qq27 := Tropic.Op.inv Mist.kit qq17
   let qq28 := DFunLike.coe V qq8
   let qq29 := Tropic.Op.div Mist.kit qq28 qq17
   let qq30 := DFunLike.coe V qq7
   let qq31 := Real.log qq30
   let qq32 := DFunLike.coe V qq4
   let qq33 := Real.log qq32
   let qq34 := DFunLike.coe V qq3
   let qq35 := Tropic.Op.mul Mist.kit qq34 qq14
   let qq36 := DFunLike.coe V (2 * Int.cast a)
   let qq37 := Tropic.Op.mul Mist.kit qq36 qq21
   let qq38 := DFunLike.coe V 2
   let qq39 := Real.log qq38
   let qq40 := DFunLike.coe V (Int.cast a)
   let qq41 := Real.log qq40
   let qq42 := Tropic.Op.mul Mist.kit qq38 qq40
   let qq43 := DFunLike.coe V qq6
   let qq44 := Real.log qq43
   let qq45 := Tropic.Op.sub Mist.kit qq44 qq31
   let qq46 := DFunLike.coe V (3 * Int.cast b)
   let qq47 := DFunLike.coe V (m ^ 2)
   let qq48 := Tropic.Op.mul Mist.kit qq46 qq47
   let qq49 := DFunLike.coe V 3
   let qq50 := Real.log qq49
   let qq51 := DFunLike.coe V (Int.cast b)
   let qq52 := Real.log qq51
   let qq53 := Tropic.Op.mul Mist.kit qq49 qq51
   let qq54 := Tropic.Op.pow Mist.kit qq21 2
   let qq55 : (Tropic.Basis Mist.kit) := { base := 121, env := Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log qq11) (Tropic.fork Mist.kit 1
                                             (fun h => Real.log r) fun h => qq13)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => qq12) fun h => Real.log qq15) (Tropic.fork Mist.kit 5 (fun h => qq16) fun h => Real.log qq17)))
                                             (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log qq18) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log qq18) qq16) fun h => Tropic.Op.sub Mist.kit
                                             (Tropic.Op.add Mist.kit (Real.log qq18) qq16) qq20)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => qq20) fun h => Tropic.Op.sub Mist.kit qq22 qq20) (Tropic.fork Mist.kit 12
                                             (fun h => qq22) fun h => Real.log qq23)))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.add Mist.kit (Real.log qq23) qq16)
                                             (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq23) qq16) qq25) fun h => qq25)) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h =>
                                             Tropic.Op.sub Mist.kit (Real.log qq26) qq25) fun h => Real.log qq26) (Tropic.fork Mist.kit 19 (fun h => Real.log qq27) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 24
                                             (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => Real.log qq28) fun h => Tropic.Op.add Mist.kit (Real.log qq28) (Real.log qq27)) (Tropic.fork Mist.kit 23 (fun h =>
                                             Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq28) (Real.log qq27)) (Real.log qq29)) fun h => Real.log qq29)) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => qq31)
                                             fun h => Tropic.Op.sub Mist.kit qq31 qq33) (Tropic.fork Mist.kit 27 (fun h => qq33) fun h => Real.log qq34))))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 31
     (Tropic.fork Mist.kit 29 (fun h => Tropic.Op.add Mist.kit (Real.log qq34) qq16) (Tropic.fork Mist.kit 30 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq34) qq16) (Real.log qq35)) fun h => Real.log qq35))
     (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log qq36) fun h => Tropic.Op.add Mist.kit (Real.log qq36) qq22) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq36) qq22)
     (Real.log qq37)) fun h => Real.log qq37))) (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 37 (Tropic.fork Mist.kit 36 (fun h => qq39) fun h => qq41) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.add Mist.kit qq39 qq41) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit qq39 qq41) (Real.log qq42))) (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Real.log qq42) fun h => Tropic.Op.sub Mist.kit qq39 (Real.log qq26)) (Tropic.fork Mist.kit 42
     (fun h => Tropic.Op.sub Mist.kit qq41 (Real.log qq26)) fun h => Tropic.Op.sub Mist.kit (Real.log qq26) (Real.log r))))) (Tropic.fork Mist.kit 50 (Tropic.fork Mist.kit 46 (Tropic.fork Mist.kit 44 (fun h => qq45) (Tropic.fork Mist.kit 45
     (fun h => qq44) fun h => Real.log qq46)) (Tropic.fork Mist.kit 48 (Tropic.fork Mist.kit 47 (fun h => Real.log qq47) fun h => Tropic.Op.add Mist.kit (Real.log qq46) (Real.log qq47)) (Tropic.fork Mist.kit 49 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq46) (Real.log qq47)) (Real.log qq48)) fun h => Real.log qq48))) (Tropic.fork Mist.kit 54 (Tropic.fork Mist.kit 52 (Tropic.fork Mist.kit 51 (fun h => qq50) fun h => qq52)
     (Tropic.fork Mist.kit 53 (fun h => Tropic.Op.add Mist.kit qq50 qq52) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit qq50 qq52) (Real.log qq53))) (Tropic.fork Mist.kit 56 (Tropic.fork Mist.kit 55 (fun h => Real.log qq53)
     fun h => Real.log qq54) (Tropic.fork Mist.kit 57 (fun h => Tropic.Op.sub Mist.kit qq50 (Real.log qq26)) fun h => Tropic.Op.sub Mist.kit qq52 (Real.log qq26)))))) }
   have qq56 := Tropic.spot_intro Mist.kit qq55 2 qq13 121 rfl rfl
   have qq57 := Tropic.spot_intro Mist.kit qq55 0 (Real.log qq11) 121 rfl rfl
   have qq58 := Tropic.spot_intro Mist.kit qq55 3 qq12 121 rfl rfl
   have qq59 := Tropic.Lin.radd _ _ _ _ qq56 _ _ qq57 _ _ qq58 (Tropic.Op.subRow Mist.kit qq12 (Real.log qq11))
   have qq60 := Tropic.spot_intro Mist.kit qq55 4 (Real.log qq15) 121 rfl rfl
   have qq61 := Tropic.spot_intro Mist.kit qq55 5 qq16 121 rfl rfl
   have qq62 := Tropic.Lin.rscale _ _ _ _ qq60 _ _ qq61 _ _ (Mist.Rule.log_pow qq14 3)
   have qq63 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq59) _ qq62
   have qq64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 121 rfl rfl) 1 5 (@Mist.Rule.log_pow r 5)) _ qq63
   have qq65 := Tropic.spot_intro Mist.kit qq55 6 (Real.log qq17) 121 rfl rfl
   have qq66 := Tropic.Lin.req _ _ _ _ qq65 _ _ qq60 (Mist.Rule.eq_log _ _ p)
   have qq67 := Tropic.Lin.rzPlus _ _ _ qq66 _ (@Tropic.Lin.rzNeg _ qq55 _ (@Tropic.Lin.rscale _ qq55 _ _ (@Tropic.spot_intro _ qq55 7 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 1 _ 121 rfl rfl) 1 2 (@Mist.Rule.log_pow r 2)))
   have qq68 := Tropic.spot_intro Mist.kit qq55 7 (Real.log qq18) 121 rfl rfl
   have qq69 := Tropic.Lin.radd _ _ _ _ qq68 _ _ qq61 _ _ (@Tropic.spot_intro _ qq55 8 _ 121 rfl rfl) rfl
   have qq70 := Tropic.spot_intro Mist.kit qq55 10 qq20 121 rfl rfl
   have qq71 := Tropic.spot_intro Mist.kit qq55 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq18) qq16) qq20) 121 rfl rfl
   have qq72 := Tropic.spot_intro Mist.kit qq55 8 (Tropic.Op.add Mist.kit (Real.log qq18) qq16) 121 rfl rfl
   have qq73 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log qq18) qq16) qq20
   have qq74 := Tropic.Lin.radd _ _ _ _ qq71 _ _ qq70 _ _ qq72 qq73
   have qq75 := Tropic.Lin.rzPlus _ _ _ qq69 _ (Tropic.Lin.rzNeg _ _ _ qq74)
   have qq76 := Tropic.Lin.rzPlus _ _ _ qq64 _ (Tropic.Lin.rzPlus _ _ _ qq67 _ qq75)
   have qq77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq55 _ (@Tropic.Lin.rscale _ qq55 _ _ (@Tropic.spot_intro _ qq55 13 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 1 _ 121 rfl rfl) 1 3 (@Mist.Rule.log_pow r 3))) _
     (@Tropic.Lin.radd _ qq55 _ _ (@Tropic.spot_intro _ qq55 13 _ 121 rfl rfl) qq16 _ qq61 _ _ (@Tropic.spot_intro _ qq55 14 _ 121 rfl rfl) rfl)
   have qq78 := Tropic.spot_intro Mist.kit qq55 12 qq22 121 rfl rfl
   have qq79 := Tropic.spot_intro Mist.kit qq55 11 (Tropic.Op.sub Mist.kit qq22 qq20) 121 rfl rfl
   have qq80 := Tropic.Lin.radd _ _ _ _ qq79 _ _ qq70 _ _ qq78 (Tropic.Op.subRow Mist.kit qq22 qq20)
   have qq81 := Tropic.spot_intro Mist.kit qq55 16 qq25 121 rfl rfl
   have qq82 := Tropic.spot_intro Mist.kit qq55 15 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq23) qq16) qq25) 121 rfl rfl
   have qq83 := Tropic.spot_intro Mist.kit qq55 14 (Tropic.Op.add Mist.kit (Real.log qq23) qq16) 121 rfl rfl
   have qq84 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log qq23) qq16) qq25
   have qq85 := Tropic.Lin.radd _ _ _ _ qq82 _ _ qq81 _ _ qq83 qq84
   have qq86 := Tropic.spot_intro Mist.kit qq55 18 (Real.log qq26) 121 rfl rfl
   have qq87 := Tropic.spot_intro Mist.kit qq55 17 (Tropic.Op.sub Mist.kit (Real.log qq26) qq25) 121 rfl rfl
   have qq88 := Tropic.Lin.radd _ _ _ _ qq87 _ _ qq81 _ _ qq86 (Tropic.Op.subRow Mist.kit (Real.log qq26) qq25)
   have qq89 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq85) _ qq88
   have qq90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq55 _ (@Tropic.Lin.radd _ qq55 _ _ (@Tropic.spot_intro _ qq55 19 _ 121 rfl rfl) _ _ qq65 _ _ (@Tropic.spot_intro _ qq55 20 _ 121 rfl rfl) (@Mist.Rule.log_inv qq17))) _
     (@Tropic.Lin.radd _ qq55 _ _ (@Tropic.spot_intro _ qq55 21 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 19 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 22 _ 121 rfl rfl) rfl)
   have qq91 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq80 _ qq77) _ (Tropic.Lin.rzPlus _ _ _ qq89 _ qq90)
   have qq92 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ qq55 qq12 _ qq58 _ _ (@Tropic.spot_intro _ qq55 24 _ 121 rfl rfl) (@Mist.Rule.eq_log qq10 qq29 (@Mist.Abs.div _ _ V qq8 _)))
   have qq93 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ qq55 _ _ (@Tropic.spot_intro _ qq55 21 _ 121 rfl rfl) qq31 _ (@Tropic.spot_intro _ qq55 25 qq31 121 rfl rfl) (@Mist.Rule.eq_log qq28 qq30 (@Mist.Abs.neg _ _ V qq7)))
   have qq94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq55 _ (@Tropic.Lin.radd _ qq55 _ _ (@Tropic.spot_intro _ qq55 23 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 24 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 22 _ 121 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ (Tropic.Lin.rzPlus _ _ _ qq92 _ qq93)
   have qq95 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ qq55 qq33 _ (@Tropic.spot_intro _ qq55 27 qq33 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 31 _ 121 rfl rfl) (@Mist.Rule.eq_log qq32 qq35 (@Mist.Abs.mul _ _ V qq3 t)))
   have qq96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq55 _ (@Tropic.Lin.radd _ qq55 _ _ (@Tropic.spot_intro _ qq55 30 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 31 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 29 _ 121 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ qq95
   have qq97 := Tropic.spot_intro Mist.kit qq55 27 qq33 121 rfl rfl
   have qq98 := Tropic.spot_intro Mist.kit qq55 25 qq31 121 rfl rfl
   have qq99 := Tropic.spot_intro Mist.kit qq55 26 (Tropic.Op.sub Mist.kit qq31 qq33) 121 rfl rfl
   have qq100 := Tropic.Lin.radd _ _ _ _ qq99 _ _ qq97 _ _ qq98 (Tropic.Op.subRow Mist.kit qq31 qq33)
   have qq101 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ qq55 28 _ 121 rfl rfl) _ _ qq61 _ _ (@Tropic.spot_intro _ qq55 29 _ 121 rfl rfl) rfl
   have qq102 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq100 _ qq101) _ qq96
   have qq103 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ qq55 _ _ (@Tropic.spot_intro _ qq55 32 _ 121 rfl rfl) qq22 _ qq78 _ _ (@Tropic.spot_intro _ qq55 33 _ 121 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ qq55 _ (@Tropic.Lin.radd _ qq55 _ _
     (@Tropic.spot_intro _ qq55 34 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 35 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 33 _ 121 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have qq104 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ qq55 _ _ (@Tropic.spot_intro _ qq55 28 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 35 _ 121 rfl rfl) (@Mist.Rule.eq_log qq34 qq37 (@Mist.Abs.mul _ _ V _ m)))
   have qq105 := Tropic.Lin.rzPlus _ _ _ qq104 _ (@Tropic.Lin.radd _ qq55 qq39 _ (@Tropic.spot_intro _ qq55 36 qq39 121 rfl rfl) qq41 _ (@Tropic.spot_intro _ qq55 37 qq41 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 38 _ 121 rfl rfl) rfl)
   have qq106 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ qq55 _ _ (@Tropic.spot_intro _ qq55 32 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 40 _ 121 rfl rfl) (@Mist.Rule.eq_log qq36 qq42 (@Mist.Abs.mul _ _ V _ _)))
   have qq107 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq55 _ (@Tropic.Lin.radd _ qq55 _ _ (@Tropic.spot_intro _ qq55 39 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 40 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 38 _ 121 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ qq106
   have qq108 := Tropic.spot_intro Mist.kit qq55 36 qq39 121 rfl rfl
   have qq109 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ qq55 41 _ 121 rfl rfl) _ _ qq86 _ _ qq108 (Tropic.Op.subRow Mist.kit qq39 (Real.log qq26))
   have qq110 := Tropic.spot_intro Mist.kit qq55 37 qq41 121 rfl rfl
   have qq111 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ qq55 42 _ 121 rfl rfl) _ _ qq86 _ _ qq110 (Tropic.Op.subRow Mist.kit qq41 (Real.log qq26))
   have qq112 := Tropic.Lin.rzPlus _ _ _ qq107 _ (Tropic.Lin.rzPlus _ _ _ qq109 _ qq111)
   have qq113 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq103 _ qq105) _ qq112
   have qq114 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq94 _ qq102) _ qq113
   have qq115 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq76 _ qq91) _ qq114
   have qq116 := Tropic.spot_intro Mist.kit qq55 20 (Tropic.Step.zero Mist.kit) 121 rfl rfl
   have qq117 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have qq121 := fun (qq119 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq26 r)) => @Iff.mp (r < 1) _ (Tropic.Op.ltNot Mist.kit r qq26) hr (@Iff.mpr _ _ (@Tropic.Op.leSub _ qq26 r) qq119)
   have qq126 := Tropic.Step.pow_odd Mist.kit qq14 qq15 1 rfl false
   have qq127 := Mist.Rule.eq_sign _ _ false (@Mist.Abs.mul ℂ Complex.instField V y v)
   have qq128 := Tropic.Step.prod_sign Mist.kit (DFunLike.coe V y) (DFunLike.coe V v) (Tropic.Op.mul Mist.kit (DFunLike.coe V y) (DFunLike.coe V v)) rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ V y)) (@And.left _ _
     (@Mist.Abs.basic _ _ V v))
   have qq129 := @Iff.mpr (Tropic.Good Mist.kit true false (DFunLike.coe V qq9)) (Tropic.Good Mist.kit true false (Tropic.Op.mul Mist.kit (DFunLike.coe V y) (DFunLike.coe V v))) qq127 qq128
   let qq130 := Tropic.Op.mul Mist.kit (DFunLike.coe V qq9) (DFunLike.coe V Y)
   have qq131 := And.left (@Mist.Abs.basic ℂ Complex.instField V Y)
   have qq132 := Tropic.Step.prod_sign Mist.kit (DFunLike.coe V qq9) (DFunLike.coe V Y) qq130 (@Eq.refl ℝ qq130) false false qq129 qq131
   have qq133 := Mist.Rule.eq_sign _ _ false (@Mist.Abs.mul ℂ Complex.instField V qq9 Y)
   have qq134 := @Iff.mpr (Tropic.Good Mist.kit true false qq17) (Tropic.Good Mist.kit true false qq130) qq133 qq132
   have qq135 := @Iff.mp (Tropic.Good Mist.kit true false qq17) (Tropic.Good Mist.kit true false qq15) (Mist.Rule.eq_sign _ _ false p) qq134
   have qq138 := fun (qq118 : Tropic.Good Mist.kit false false qq18) => have qq122 := (@Iff.mp (Tropic.Good Mist.kit false false qq18) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r qq18 1 rfl) qq118 :);
     have qq123 := (@Iff.mpr (Tropic.Good Mist.kit false false qq11) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r qq11 4 rfl) qq122 :); have qq124 := (Iff.mp (Tropic.Step.pow_odd Mist.kit r qq11 2 rfl true)
     (Tropic.Step.of_zero _ _ true qq123) :); have qq125 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit r qq23 1 rfl true) qq124 :); have qq136 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ qq125 (Iff.mp qq126 qq135) :);
     have qq137 := (Mist.Rule.bridge_nn qq26 qq24 true (@Iff.mp _ _ (@Tropic.Op.leSub _ qq26 qq24) b2) qq136 :); (Mist.Rule.bridge_pn qq26 r false qq121 hr0 qq137 :)
   have qq140 := Tropic.Step.pow_odd Mist.kit qq14 qq15 1 rfl true
   have qq141 := Tropic.Step.pow_zero_link Mist.kit qq14 qq15 2 rfl
   have qq144 := Iff.mpr (Tropic.Step.pow_odd Mist.kit r qq23 1 rfl false) hr0
   have qq147 := fun (qq139 : Tropic.Good Mist.kit false false qq14) => have qq142 := (@Iff.mpr (Tropic.Good Mist.kit false false qq15) (Tropic.Good Mist.kit false false qq14) qq141 qq139 :); have qq143 := (Iff.mp qq140
     (Tropic.Step.of_zero _ _ true qq142) :); have qq145 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ qq24) _ _ qq144 qq143 :); have qq146 := (Mist.Rule.bridge_nn qq26 qq24 true (@Iff.mp _ _ (@Tropic.Op.leSub _ qq26 qq24) b2) qq145 :);
     (Mist.Rule.bridge_pn qq26 r false qq121 hr0 qq146 :)
   have qq148 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl qq138 qq147)
   have qq149 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq18) qq16) qq20) false qq148
   have qq150 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 20))) (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq116 qq117) (Tropic.Pack.spot (Nat.pow 121 9)) (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq71 qq149)
   have qq151 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq13 _ qq115) _ qq150
   have qq156 := @Mist.Abs.div ℂ Complex.instField V qq8 (qq9 * Y)
   have qq157 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.neg ℂ Complex.instField V qq7)
   have qq159 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ qq55 _ (@Tropic.Lin.rscale _ qq55 _ _ qq68 _ _ (@Tropic.spot_intro _ qq55 1 _ 121 rfl rfl) 1 2 (@Mist.Rule.log_pow r 2))) 2
   have qq160 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq66 _ qq159) _ (@Tropic.Lin.rzPlus _ qq55 _ (@Tropic.Lin.rzTimes _ qq55 _ qq69 2) _ (@Tropic.Lin.rzTimes _ qq55 _ (Tropic.Lin.rzNeg _ _ _ qq74) 2))
   have qq161 := Tropic.spot_intro Mist.kit qq55 43 (Tropic.Op.sub Mist.kit (Real.log qq26) (Real.log r)) 121 rfl rfl
   have qq162 := Tropic.spot_intro Mist.kit qq55 1 (Real.log r) 121 rfl rfl
   have qq163 := Tropic.Op.subRow Mist.kit (Real.log qq26) (Real.log r)
   have qq164 := Tropic.Lin.radd _ _ _ _ qq161 _ _ qq162 _ _ qq86 qq163
   have qq165 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ qq164) 2
   have qq166 := Tropic.Lin.rzPlus _ _ _ qq165 _ (@Tropic.Lin.rzNeg _ qq55 _ (@Tropic.Lin.radd _ qq55 _ _ (@Tropic.spot_intro _ qq55 19 _ 121 rfl rfl) _ _ qq65 _ _ qq116 (@Mist.Rule.log_inv qq17)))
   have qq167 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ qq55 _ (@Tropic.Lin.rzTimes _ qq55 _ qq80 2) _ qq77) _ (Tropic.Lin.rzPlus _ _ _ qq89 _ qq166)
   have qq168 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq64 _ qq160) _ qq167
   have qq169 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq55 _ (@Tropic.Lin.radd _ qq55 _ _ (@Tropic.spot_intro _ qq55 23 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 24 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 22 _ 121 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ qq92
   have qq170 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ qq55 _ _ (@Tropic.spot_intro _ qq55 21 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 19 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 22 _ 121 rfl rfl) rfl) _ qq169
   have qq171 := Tropic.spot_intro Mist.kit qq55 44 qq45 121 rfl rfl
   have qq172 := Tropic.spot_intro Mist.kit qq55 45 qq44 121 rfl rfl
   have qq173 := Tropic.Lin.radd Mist.kit qq55 qq45 (Tropic.Pack.spot (Nat.pow 121 44)) qq171 qq31 (Tropic.Pack.spot (Nat.pow 121 25)) qq98 qq44 (Tropic.Pack.spot (Nat.pow 121 45)) qq172 (Tropic.Op.subRow Mist.kit qq44 qq31)
   have qq174 := Tropic.Lin.rzNeg Mist.kit qq55 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 44)) (Tropic.Pack.spot (Nat.pow 121 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 45)))) qq173
   have qq175 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ qq55 _ _ (@Tropic.spot_intro _ qq55 46 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 47 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 48 _ 121 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg _ qq55 _ (@Tropic.Lin.radd _ qq55 _ _ (@Tropic.spot_intro _ qq55 49 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 50 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 48 _ 121 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have qq176 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq93 _ qq174) _ qq175
   have qq177 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ qq55 qq44 _ qq172 _ _ (@Tropic.spot_intro _ qq55 50 _ 121 rfl rfl) (@Mist.Rule.eq_log qq43 qq48 (@Mist.Abs.mul _ _ V _ _)))
   have qq178 := Tropic.Lin.rzPlus _ _ _ qq177 _ (@Tropic.Lin.radd _ qq55 qq50 _ (@Tropic.spot_intro _ qq55 51 qq50 121 rfl rfl) qq52 _ (@Tropic.spot_intro _ qq55 52 qq52 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 53 _ 121 rfl rfl) rfl)
   have qq179 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ qq55 _ _ (@Tropic.spot_intro _ qq55 46 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 55 _ 121 rfl rfl) (@Mist.Rule.eq_log qq46 qq53 (@Mist.Abs.mul _ _ V _ _)))
   have qq180 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq55 _ (@Tropic.Lin.radd _ qq55 _ _ (@Tropic.spot_intro _ qq55 54 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 55 _ 121 rfl rfl) _ _ (@Tropic.spot_intro _ qq55 53 _ 121 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ qq179
   have qq181 := Tropic.spot_intro Mist.kit qq55 47 (Real.log qq47) 121 rfl rfl
   have qq182 := Tropic.spot_intro Mist.kit qq55 56 (Real.log qq54) 121 rfl rfl
   have qq183 := Mist.Rule.eq_log _ _ (@Mist.Abs.pow ℂ Complex.instField V m 2)
   have qq184 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ qq181 _ _ qq182 qq183)
   have qq185 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq55 _ (@Tropic.Lin.rscale _ qq55 _ _ (@Tropic.spot_intro _ qq55 56 _ 121 rfl rfl) qq22 _ qq78 1 2 (@Mist.Rule.log_pow qq21 2))) _ qq184
   have qq186 := Tropic.spot_intro Mist.kit qq55 51 qq50 121 rfl rfl
   have qq187 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ qq55 57 _ 121 rfl rfl) _ _ qq86 _ _ qq186 (Tropic.Op.subRow Mist.kit qq50 (Real.log qq26))
   have qq188 := Tropic.spot_intro Mist.kit qq55 52 qq52 121 rfl rfl
   have qq189 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ qq55 58 _ 121 rfl rfl) _ _ qq86 _ _ qq188 (Tropic.Op.subRow Mist.kit qq52 (Real.log qq26))
   have qq190 := Tropic.Lin.rzPlus _ _ _ qq185 _ (Tropic.Lin.rzPlus _ _ _ qq187 _ qq189)
   have qq191 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq178 _ qq180) _ qq190
   have qq192 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq170 _ qq176) _ qq191
   have qq193 := Tropic.Lin.ofZero _ _ true qq13 _ (Tropic.Lin.rzPlus _ _ _ qq168 _ qq192)
   have qq194 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 121 9)) (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq71 qq149) 2
   have qq195 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 20))) (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq116 qq117) _ qq194
   have qq200 := Tropic.Step.inv_good Mist.kit qq17 qq27 rfl true false
   have qq201 := @Iff.mpr (Tropic.Good Mist.kit true false qq27) (Tropic.Good Mist.kit true false qq17) qq200 qq134
   have qq204 := Iff.mpr (Tropic.Step.pow_odd Mist.kit r qq11 2 rfl false) hr0
   have qq207 := @Mist.Abs.mul ℂ Complex.instField V (3 * Int.cast b) (m ^ 2)
   have qq208 := @Mist.Abs.mul ℂ Complex.instField V 3 (Int.cast b)
   have qq209 := Tropic.Step.prod_sign Mist.kit qq49 qq51 qq53 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ V _)) (@And.left _ _ (@Mist.Abs.basic _ _ V _))
   have qq210 := @Iff.mpr (Tropic.Good Mist.kit true false qq46) (Tropic.Good Mist.kit true false qq53) (Mist.Rule.eq_sign _ _ false qq208) qq209
   have qq211 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.pow ℂ Complex.instField V m 2)
   have qq212 := Tropic.Step.pow_zero_link Mist.kit qq21 qq54 1 rfl
   have qq230 := fun (qq223 : Tropic.Good Mist.kit false false qq23) => have qq224 := (@Iff.mp (Tropic.Good Mist.kit false false qq23) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r qq23 2 rfl) qq223 :);
     have qq225 := (@Iff.mpr (Tropic.Good Mist.kit false false qq11) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r qq11 4 rfl) qq224 :); have qq226 := (Iff.mp (Tropic.Step.pow_odd Mist.kit r qq11 2 rfl true)
     (Tropic.Step.of_zero _ _ true qq225) :); have qq227 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit r qq23 1 rfl true) qq226 :); have qq228 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ qq227 (Iff.mp qq126 qq135) :);
     have qq229 := (Mist.Rule.bridge_nn qq26 qq24 true (@Iff.mp _ _ (@Tropic.Op.leSub _ qq26 qq24) b2) qq228 :); (Mist.Rule.bridge_pn qq26 r false qq121 hr0 qq229 :)
   have qq231 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl qq230 qq147)
   have qq232 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq23) qq16) qq25) false qq231
   have qq234 := Tropic.Step.of_zero Mist.kit (Real.log qq26) true Real.log_one
   have qq235 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 18))) (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq86 qq234) 3
   have qq236 := Mist.Rule.bridge_lr qq26 qq24 false (@Iff.mp _ _ (@Tropic.Op.leSub _ qq26 qq24) b2) (Mist.Rule.bridge_pn qq26 r false qq121 hr0)
   have qq237 := Tropic.Lin.ofGood _ _ true qq13 true _ _ qq87 qq236
   have qq238 := Tropic.Lin.plus _ _ _ _ _ qq235 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 17))) qq237
   have qq242 := fun (qq240 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit qq26 r)) => @Iff.mp (r < 1) _ (Tropic.Op.ltNot Mist.kit r qq26) hr (@Iff.mpr _ _ (@Tropic.Op.leSub _ qq26 r) (@Tropic.Step.sign_cover _ _ qq240))
   have qq246 := fun (qq243 : Tropic.Good Mist.kit true true r) => have qq244 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (@Iff.mpr _ _ (Tropic.Step.pow_odd Mist.kit r qq23 1 rfl true) qq243) (Iff.mp qq126 qq135) :);
     have qq245 := (Mist.Rule.bridge_nn qq26 qq24 true (@Iff.mp _ _ (@Tropic.Op.leSub _ qq26 qq24) b2) qq244 :); (Mist.Rule.bridge_pn qq26 r false qq121 hr0 qq245 :)
   have qq247 := Mist.Rule.bridge_l qq26 r false (Classical.byContradiction qq242) qq246
   have qq248 := Tropic.Lin.ofGood _ _ true qq13 false _ _ qq161 qq247
   have qq249 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 121 43)) qq248 2
   have qq256 := Tropic.Step.inv_good Mist.kit qq17 qq27 rfl true true
   have qq261 := fun (qq255 : Tropic.Good Mist.kit false false qq27) => have qq257 := (@Iff.mp (Tropic.Good Mist.kit true true qq27) (Tropic.Good Mist.kit true true qq17) qq256 (Tropic.Step.of_zero _ _ true qq255) :); have qq258 := (@Iff.mp
     (Tropic.Good Mist.kit true true qq17) (Tropic.Good Mist.kit true true qq15) (Mist.Rule.eq_sign _ _ true p) qq257 :); have qq259 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ qq144 (Iff.mp qq140 qq258) :);
     have qq260 := (Mist.Rule.bridge_nn qq26 qq24 true (@Iff.mp _ _ (@Tropic.Op.leSub _ qq26 qq24) b2) qq259 :); (Mist.Rule.bridge_pn qq26 r false qq121 hr0 qq260 :)
   have qq270 := Mist.Rule.eq_sign _ _ false (@Mist.Abs.pow ℂ Complex.instField V m 2)
   have qq271 := @Iff.mpr (Tropic.Good Mist.kit true false qq47) (Tropic.Good Mist.kit true false qq54) qq270 (Tropic.Step.pow_even Mist.kit qq21 qq54 1 rfl)
   have qq325 := fun (qq322 : Tropic.Good Mist.kit true true qq11) => have qq323 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (@Iff.mpr _ _ (Tropic.Step.pow_odd Mist.kit r qq23 1 rfl true) (@Iff.mp _ _
     (Tropic.Step.pow_odd Mist.kit r qq11 2 rfl true) qq322)) (Iff.mp qq126 qq135) :); have qq324 := (Mist.Rule.bridge_nn qq26 qq24 true (@Iff.mp _ _ (@Tropic.Op.leSub _ qq26 qq24) b2) qq323 :);
     (Mist.Rule.bridge_pn qq26 r false qq121 hr0 qq324 :)
   have qq329 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.mul ℂ Complex.instField V qq3 t)
   have qq330 := @Mist.Abs.mul ℂ Complex.instField V (2 * Int.cast a) m
   have qq331 := @Mist.Abs.mul ℂ Complex.instField V 2 (Int.cast a)
   have qq332 := Tropic.Step.prod_sign Mist.kit qq38 qq40 qq42 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ V _)) (@And.left _ _ (@Mist.Abs.basic _ _ V _))
   have qq333 := @Iff.mpr (Tropic.Good Mist.kit true false qq36) (Tropic.Good Mist.kit true false qq42) (Mist.Rule.eq_sign _ _ false qq331) qq332
   have qq346 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 18))) (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq86 qq234) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 17))) qq237
   have qq363 := And.left (@Mist.Abs.basic ℂ Complex.instField V m)
   have qq445 := fun (qq1 : ¬qq10 ≤ r ^ 5) => have qq155 := (fun (qq153 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq10 qq11)) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ qq10 qq11) qq153) :); have qq206 := (fun
     (qq198 : Tropic.Good Mist.kit true true qq30) => have qq199 := (@Iff.mpr (Tropic.Good Mist.kit true true qq28) (Tropic.Good Mist.kit true true qq30) qq157 qq198 :); have qq202 := (Tropic.Step.prod_sign _ _ _ qq29
     (Tropic.Op.divRow Mist.kit qq28 qq17) _ _ qq199 qq201 :); have qq203 := (@Iff.mpr (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq29) (Mist.Rule.eq_sign _ _ true qq156) qq202 :);
     (Mist.Rule.bridge_pn qq10 qq11 false qq155 qq204 qq203 :) :); have qq254 := (fun (qq250 : Tropic.Good Mist.kit false false qq28) => have qq251 := (Tropic.Step.prod_sign _ _ _ qq29 (Tropic.Op.divRow Mist.kit qq28 qq17) _ _
     (Tropic.Step.of_zero Mist.kit qq28 true qq250) qq201 :); have qq252 := (@Iff.mpr (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq29) (Mist.Rule.eq_sign _ _ true qq156) qq251 :);
     (Mist.Rule.bridge_pn qq10 qq11 false qq155 qq204 qq252 :) :); have qq262 := (Tropic.Step.prod_nz Mist.kit qq28 qq27 qq29 (Tropic.Op.divRow Mist.kit qq28 qq17) qq254 qq261 :); have qq263 := (Mist.Rule.log_mul _ _ _
     (Tropic.Op.divRow Mist.kit qq28 qq17) qq262 :); have qq264 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq28) (Real.log qq27)) (Real.log qq29)) false qq263 :);
     have qq265 := (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (@Tropic.spot_intro _ qq55 23 _ 121 rfl rfl) qq264 :); have qq327 := (fun (qq158 : ¬DFunLike.coe V (qq4 - qq6) ≤ qq32) => have qq197 := (@Iff.mp _ (Tropic.Good Mist.kit false false
     (Tropic.Op.sub Mist.kit qq43 qq30)) (Tropic.Op.eqSub Mist.kit qq43 qq30) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub _ _ V qq4 qq6 qqi1)) qq158) :); have qq219 := (fun (qq196 : Tropic.Good Mist.kit true true qq21) =>
     have qq213 := (Tropic.Step.sign_zero Mist.kit qq21 (@And.left _ _ (@Mist.Abs.basic _ _ V m)) qq196 :); have qq214 := (@Iff.mpr (Tropic.Good Mist.kit false false qq54) (Tropic.Good Mist.kit false false qq21) qq212 qq213 :);
     have qq215 := (@Iff.mpr (Tropic.Good Mist.kit true true qq47) (Tropic.Good Mist.kit true true qq54) qq211 (Tropic.Step.of_zero _ _ true qq214) :); have qq216 := (Tropic.Step.prod_sign _ _ _ qq48 rfl _ _ qq210 qq215 :);
     have qq217 := (@Iff.mpr (Tropic.Good Mist.kit true true qq43) (Tropic.Good Mist.kit true true qq48) (Mist.Rule.eq_sign _ _ true qq207) qq216 :); (Mist.Rule.bridge_np qq43 qq30 false
     (Tropic.Step.of_zero _ _ false qq197) qq206 qq217 :) :); have qq220 := (Mist.Rule.bridge_lr qq21 qq19 false (@Iff.mp _ _ (@Tropic.Op.leSub _ qq21 qq19) b1) qq219 :);
     have qq221 := (Tropic.Lin.ofGood _ _ true qq13 true _ _ qq79 qq220 :); have qq222 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 11))) qq221 2 :); have qq233 := (Tropic.Lin.plus _ _ _ _ _ qq222
     (Tropic.Pack.spot (Nat.pow 121 15)) (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq82 qq232) :); have qq239 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq193 _ qq195) _ (Tropic.Lin.plus _ _ _ _ _ qq233 _ qq238) :);
     have qq266 := (Tropic.Step.of_zero Mist.kit qq45 false (Mist.Rule.bridge_eq _ _ qq197) :); have qq267 := (Tropic.Lin.ofGood Mist.kit qq55 true qq13 false qq45 (Tropic.Pack.spot (Nat.pow 121 44)) qq171 qq266 :);
     have qq268 := (Tropic.Lin.plus Mist.kit qq55 true qq13 (Tropic.Pack.spot (Nat.pow 121 23)) qq265 (Tropic.Pack.spot (Nat.pow 121 44)) qq267 :); have qq275 := (fun (qq269 : Tropic.Good Mist.kit false false qq46) =>
     have qq272 := (Tropic.Step.prod_sign _ _ _ qq48 (@Eq.refl ℝ qq48) _ _ (Tropic.Step.of_zero Mist.kit qq46 true qq269) qq271 :); have qq273 := (@Iff.mpr (Tropic.Good Mist.kit true true qq43) (Tropic.Good Mist.kit true true qq48)
     (Mist.Rule.eq_sign _ _ true qq207) qq272 :); (Mist.Rule.bridge_np qq43 qq30 false (Tropic.Step.of_zero _ _ false qq197) qq206 qq273 :) :); have qq280 := (fun (qq276 : Tropic.Good Mist.kit false false qq47) =>
     have qq277 := (Tropic.Step.prod_sign _ _ _ qq48 rfl _ _ qq210 (Tropic.Step.of_zero Mist.kit qq47 true qq276) :); have qq278 := (@Iff.mpr (Tropic.Good Mist.kit true true qq43) (Tropic.Good Mist.kit true true qq48)
     (Mist.Rule.eq_sign _ _ true qq207) qq277 :); (Mist.Rule.bridge_np qq43 qq30 false (Tropic.Step.of_zero _ _ false qq197) qq206 qq278 :) :); have qq281 := (Tropic.Step.prod_nz Mist.kit qq46 qq47 qq48 rfl qq275 qq280 :);
     have qq282 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq46) (Real.log qq47)) (Real.log qq48)) false (Mist.Rule.log_mul _ _ _ rfl qq281) :);
     have qq283 := (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (@Tropic.spot_intro _ qq55 49 _ 121 rfl rfl) qq282 :); have qq290 := (fun (qq284 : Tropic.Good Mist.kit false false qq49) =>
     have qq285 := (Tropic.Step.prod_sign _ _ qq51 qq53 rfl _ false (Tropic.Step.of_zero Mist.kit qq49 true qq284) (@And.left _ _ (@Mist.Abs.basic _ _ V _)) :); have qq286 := (@Iff.mpr (Tropic.Good Mist.kit true true qq46)
     (Tropic.Good Mist.kit true true qq53) (Mist.Rule.eq_sign _ _ true qq208) qq285 :); have qq287 := (Tropic.Step.prod_sign _ _ _ qq48 rfl _ _ qq286 qq271 :); have qq288 := (@Iff.mpr (Tropic.Good Mist.kit true true qq43)
     (Tropic.Good Mist.kit true true qq48) (Mist.Rule.eq_sign _ _ true qq207) qq287 :); (Mist.Rule.bridge_np qq43 qq30 false (Tropic.Step.of_zero _ _ false qq197) qq206 qq288 :) :); have qq297 := (fun
     (qq291 : Tropic.Good Mist.kit false false qq51) => have qq292 := (Tropic.Step.prod_sign _ qq49 _ qq53 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ V _)) (Tropic.Step.of_zero Mist.kit qq51 true qq291) :); have qq293 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq46) (Tropic.Good Mist.kit true true qq53) (Mist.Rule.eq_sign _ _ true qq208) qq292 :); have qq294 := (Tropic.Step.prod_sign _ _ _ qq48 rfl _ _ qq293 qq271 :); have qq295 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq43) (Tropic.Good Mist.kit true true qq48) (Mist.Rule.eq_sign _ _ true qq207) qq294 :); (Mist.Rule.bridge_np qq43 qq30 false (Tropic.Step.of_zero _ _ false qq197) qq206 qq295 :) :);
     have qq298 := (Tropic.Step.prod_nz Mist.kit qq49 qq51 qq53 rfl qq290 qq297 :); have qq299 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit qq50 qq52) (Real.log qq53)) false
     (Mist.Rule.log_mul _ _ _ rfl qq298) :); have qq300 := (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (@Tropic.spot_intro _ qq55 54 _ 121 rfl rfl) qq299 :); have qq301 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 121 49)) qq283
     (Tropic.Pack.spot (Nat.pow 121 54)) qq300 :); have qq308 := (fun (qq302 : Tropic.Good Mist.kit true true qq49) => have qq303 := (Tropic.Step.prod_sign _ _ qq51 qq53 rfl _ false qq302 (@And.left _ _ (@Mist.Abs.basic _ _ V _)) :);
     have qq304 := (@Iff.mpr (Tropic.Good Mist.kit true true qq46) (Tropic.Good Mist.kit true true qq53) (Mist.Rule.eq_sign _ _ true qq208) qq303 :); have qq305 := (Tropic.Step.prod_sign _ _ _ qq48 rfl _ _ qq304 qq271 :);
     have qq306 := (@Iff.mpr (Tropic.Good Mist.kit true true qq43) (Tropic.Good Mist.kit true true qq48) (Mist.Rule.eq_sign _ _ true qq207) qq305 :); (Mist.Rule.bridge_np qq43 qq30 false
     (Tropic.Step.of_zero _ _ false qq197) qq206 qq306 :) :); have qq309 := (Mist.Rule.bridge_lr qq49 qq26 false (@Iff.mp _ _ (@Tropic.Op.leSub _ qq49 qq26) (@Mist.Ultra.num _ _ V qqi1 3 qq5)) qq308 :);
     have qq310 := (Tropic.Lin.ofGood _ _ true qq13 true _ _ (@Tropic.spot_intro _ qq55 57 _ 121 rfl rfl) qq309 :); have qq317 := (fun (qq311 : Tropic.Good Mist.kit true true qq51) =>
     have qq312 := (Tropic.Step.prod_sign _ qq49 _ qq53 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ V _)) qq311 :); have qq313 := (@Iff.mpr (Tropic.Good Mist.kit true true qq46) (Tropic.Good Mist.kit true true qq53)
     (Mist.Rule.eq_sign _ _ true qq208) qq312 :); have qq314 := (Tropic.Step.prod_sign _ _ _ qq48 rfl _ _ qq313 qq271 :); have qq315 := (@Iff.mpr (Tropic.Good Mist.kit true true qq43) (Tropic.Good Mist.kit true true qq48)
     (Mist.Rule.eq_sign _ _ true qq207) qq314 :); (Mist.Rule.bridge_np qq43 qq30 false (Tropic.Step.of_zero _ _ false qq197) qq206 qq315 :) :); have qq318 := (Mist.Rule.bridge_lr qq51 qq26 false (@Iff.mp _ _ (@Tropic.Op.leSub _ qq51 qq26)
     (@Mist.Ultra.int _ _ V qqi1 b)) qq317 :); have qq319 := (Tropic.Lin.ofGood _ _ true qq13 true _ _ (@Tropic.spot_intro _ qq55 58 _ 121 rfl rfl) qq318 :); have qq320 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 121 57))) qq310 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 58))) qq319 :); have qq321 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq249 _ qq268) _ (Tropic.Lin.plus _ _ _ _ _ qq301 _ qq320) :);
     (Tropic.Lin.finish Mist.kit qq55 true qq13 true (Tropic.Pack.spot (Nat.pow 121 2)) qq56 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 121 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 121 1)) 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 121 2)) (Tropic.Pack.spot (Nat.pow 121 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 121 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 121 5)) 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 4)))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 121 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 121 1)) 2)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 121 7)) (Tropic.Pack.spot (Nat.pow 121 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 8)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 121 9)) (Tropic.Pack.spot (Nat.pow 121 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 8))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 121 11)) (Tropic.Pack.spot (Nat.pow 121 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 12)))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 121 13)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 121 1)) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 13)) (Tropic.Pack.spot (Nat.pow 121 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 121 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 15)) (Tropic.Pack.spot (Nat.pow 121 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 121 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 17)) (Tropic.Pack.spot (Nat.pow 121 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 18))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 43)) (Tropic.Pack.spot (Nat.pow 121 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 18))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 19)) (Tropic.Pack.spot (Nat.pow 121 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 20))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 21)) (Tropic.Pack.spot (Nat.pow 121 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 121 23)) (Tropic.Pack.spot (Nat.pow 121 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 22))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 3)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 121 24))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 25))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 44)) (Tropic.Pack.spot (Nat.pow 121 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 45)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 121 46)) (Tropic.Pack.spot (Nat.pow 121 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 48)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 49))
     (Tropic.Pack.spot (Nat.pow 121 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 48)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 45))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 50))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 51)) (Tropic.Pack.spot (Nat.pow 121 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 53)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 54)) (Tropic.Pack.spot (Nat.pow 121 55))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 53))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 46)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 55))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 121 56)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 121 12)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 47)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 56))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 57)) (Tropic.Pack.spot (Nat.pow 121 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 51)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 121 58)) (Tropic.Pack.spot (Nat.pow 121 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 52))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 20))) (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 121 9)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 11))) 2) (Tropic.Pack.spot (Nat.pow 121 15))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 18))) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 121 43)) 2) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 121 23)) (Tropic.Pack.spot (Nat.pow 121 44)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 49)) (Tropic.Pack.spot (Nat.pow 121 54))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 121 57))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 58))))))) (Tropic.Lin.plus _ _ _ _ _ qq239 _ qq321) 0 (@Tropic.checked _ qq55 _ 121 rfl rfl) (Mist.Rule.bridge_s qq10 qq11 false qq155 qq325) :) :);
     have qq328 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq30 qq32)) (Tropic.Op.leSub Mist.kit qq30 qq32) (Classical.byContradiction qq327) :); have qq342 := (fun (qq152 : Tropic.Good Mist.kit true true qq21) =>
     have qq334 := (Tropic.Step.prod_sign _ _ _ qq37 rfl _ _ qq333 qq152 :); have qq335 := (@Iff.mpr (Tropic.Good Mist.kit true true qq34) (Tropic.Good Mist.kit true true qq37) (Mist.Rule.eq_sign _ _ true qq330) qq334 :);
     have qq336 := (Tropic.Step.prod_sign _ _ _ qq35 rfl _ _ qq335 (Iff.mp qq126 qq135) :); have qq337 := (@Iff.mpr (Tropic.Good Mist.kit true true qq32) (Tropic.Good Mist.kit true true qq35) qq329 qq336 :); have qq338 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq28) (Tropic.Good Mist.kit true true qq30) qq157 (Mist.Rule.bridge_nn qq30 qq32 true qq328 qq337) :); have qq339 := (Tropic.Step.prod_sign _ _ _ qq29
     (Tropic.Op.divRow Mist.kit qq28 qq17) _ _ qq338 qq201 :); have qq340 := (@Iff.mpr (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq29) (Mist.Rule.eq_sign _ _ true qq156) qq339 :);
     (Mist.Rule.bridge_pn qq10 qq11 false qq155 qq204 qq340 :) :); have qq343 := (Mist.Rule.bridge_lr qq21 qq19 false (@Iff.mp _ _ (@Tropic.Op.leSub _ qq21 qq19) b1) qq342 :);
     have qq344 := (Tropic.Lin.ofGood _ _ true qq13 true _ _ qq79 qq343 :); have qq345 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 11))) qq344 (Tropic.Pack.spot (Nat.pow 121 15))
     (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq82 qq232) :); have qq347 := (Tropic.Lin.plus _ _ _ _ _ qq151 _ (Tropic.Lin.plus _ _ _ _ _ qq345 _ qq346) :); have qq355 := (fun (qq348 : Tropic.Good Mist.kit false false qq34) =>
     have qq349 := (Tropic.Step.prod_sign _ _ _ qq35 rfl _ _ (Tropic.Step.of_zero Mist.kit qq34 true qq348) (Iff.mp qq126 qq135) :); have qq350 := (@Iff.mpr (Tropic.Good Mist.kit true true qq32)
     (Tropic.Good Mist.kit true true qq35) qq329 qq349 :); have qq351 := (@Iff.mpr (Tropic.Good Mist.kit true true qq28) (Tropic.Good Mist.kit true true qq30) qq157 (Mist.Rule.bridge_nn qq30 qq32 true qq328 qq350) :);
     have qq352 := (Tropic.Step.prod_sign _ _ _ qq29 (Tropic.Op.divRow Mist.kit qq28 qq17) _ _ qq351 qq201 :); have qq353 := (@Iff.mpr (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq29)
     (Mist.Rule.eq_sign _ _ true qq156) qq352 :); (Mist.Rule.bridge_pn qq10 qq11 false qq155 qq204 qq353 :) :); have qq356 := (Tropic.Step.prod_nz Mist.kit qq34 qq14 qq35 rfl qq355 qq147 :); have qq357 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq34) qq16) (Real.log qq35)) false (Mist.Rule.log_mul _ _ _ rfl qq356) :); have qq358 := (Tropic.Lin.ofGood _ _ _ qq13 _ _ _
     (@Tropic.spot_intro _ qq55 30 _ 121 rfl rfl) qq357 :); have qq359 := (Tropic.Lin.ofGood _ _ true qq13 true _ _ qq99 (Mist.Rule.bridge_lr qq30 qq32 false qq328 qq206) :); have qq360 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 121 26))) qq359 (Tropic.Pack.spot (Nat.pow 121 30)) qq358 :); have qq361 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 121 23)) qq265 _ qq360 :); have qq372 := (fun
     (qq362 : Tropic.Good Mist.kit false false qq36) => have qq364 := (Tropic.Step.prod_sign Mist.kit qq36 qq21 qq37 (@Eq.refl ℝ qq37) true false (Tropic.Step.of_zero Mist.kit qq36 true qq362) qq363 :); have qq365 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq34) (Tropic.Good Mist.kit true true qq37) (Mist.Rule.eq_sign _ _ true qq330) qq364 :); have qq366 := (Tropic.Step.prod_sign _ _ _ qq35 rfl _ _ qq365 (Iff.mp qq126 qq135) :); have qq367 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq32) (Tropic.Good Mist.kit true true qq35) qq329 qq366 :); have qq368 := (@Iff.mpr (Tropic.Good Mist.kit true true qq28) (Tropic.Good Mist.kit true true qq30) qq157
     (Mist.Rule.bridge_nn qq30 qq32 true qq328 qq367) :); have qq369 := (Tropic.Step.prod_sign _ _ _ qq29 (Tropic.Op.divRow Mist.kit qq28 qq17) _ _ qq368 qq201 :); have qq370 := (@Iff.mpr (Tropic.Good Mist.kit true true qq10)
     (Tropic.Good Mist.kit true true qq29) (Mist.Rule.eq_sign _ _ true qq156) qq369 :); (Mist.Rule.bridge_pn qq10 qq11 false qq155 qq204 qq370 :) :); have qq382 := (fun (qq373 : Tropic.Good Mist.kit false false qq21) =>
     have qq374 := (Tropic.Step.prod_sign _ _ _ qq37 rfl _ _ qq333 (Tropic.Step.of_zero Mist.kit qq21 true qq373) :); have qq375 := (@Iff.mpr (Tropic.Good Mist.kit true true qq34) (Tropic.Good Mist.kit true true qq37)
     (Mist.Rule.eq_sign _ _ true qq330) qq374 :); have qq376 := (Tropic.Step.prod_sign _ _ _ qq35 (@Eq.refl ℝ qq35) _ _ qq375 (Iff.mp qq126 qq135) :); have qq377 := (@Iff.mpr (Tropic.Good Mist.kit true true qq32)
     (Tropic.Good Mist.kit true true qq35) qq329 qq376 :); have qq378 := (@Iff.mpr (Tropic.Good Mist.kit true true qq28) (Tropic.Good Mist.kit true true qq30) qq157 (Mist.Rule.bridge_nn qq30 qq32 true qq328 qq377) :);
     have qq379 := (Tropic.Step.prod_sign _ _ _ qq29 (Tropic.Op.divRow Mist.kit qq28 qq17) _ _ qq378 qq201 :); have qq380 := (@Iff.mpr (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq29)
     (Mist.Rule.eq_sign _ _ true qq156) qq379 :); (Mist.Rule.bridge_pn qq10 qq11 false qq155 qq204 qq380 :) :); have qq383 := (Tropic.Step.prod_nz Mist.kit qq36 qq21 qq37 rfl qq372 qq382 :); have qq384 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq36) qq22) (Real.log qq37)) false (Mist.Rule.log_mul _ _ _ rfl qq383) :); have qq385 := (Tropic.Lin.ofGood _ _ _ qq13 _ _ _
     (@Tropic.spot_intro _ qq55 34 _ 121 rfl rfl) qq384 :); have qq397 := (fun (qq386 : Tropic.Good Mist.kit false false qq38) => have qq387 := (Tropic.Step.prod_sign _ _ qq40 qq42 rfl _ false (Tropic.Step.of_zero Mist.kit qq38 true qq386)
     (@And.left _ _ (@Mist.Abs.basic _ _ V _)) :); have qq388 := (@Iff.mpr (Tropic.Good Mist.kit true true qq36) (Tropic.Good Mist.kit true true qq42) (Mist.Rule.eq_sign _ _ true qq331) qq387 :);
     have qq389 := (Tropic.Step.prod_sign Mist.kit qq36 qq21 qq37 (@Eq.refl ℝ qq37) true false qq388 qq363 :); have qq390 := (@Iff.mpr (Tropic.Good Mist.kit true true qq34) (Tropic.Good Mist.kit true true qq37)
     (Mist.Rule.eq_sign _ _ true qq330) qq389 :); have qq391 := (Tropic.Step.prod_sign _ _ _ qq35 rfl _ _ qq390 (Iff.mp qq126 qq135) :); have qq392 := (@Iff.mpr (Tropic.Good Mist.kit true true qq32)
     (Tropic.Good Mist.kit true true qq35) qq329 qq391 :); have qq393 := (@Iff.mpr (Tropic.Good Mist.kit true true qq28) (Tropic.Good Mist.kit true true qq30) qq157 (Mist.Rule.bridge_nn qq30 qq32 true qq328 qq392) :);
     have qq394 := (Tropic.Step.prod_sign _ _ _ qq29 (Tropic.Op.divRow Mist.kit qq28 qq17) _ _ qq393 qq201 :); have qq395 := (@Iff.mpr (Tropic.Good Mist.kit true true qq10) (Tropic.Good Mist.kit true true qq29)
     (Mist.Rule.eq_sign _ _ true qq156) qq394 :); (Mist.Rule.bridge_pn qq10 qq11 false qq155 qq204 qq395 :) :); have qq409 := (fun (qq398 : Tropic.Good Mist.kit false false qq40) =>
     have qq399 := (Tropic.Step.prod_sign _ qq38 _ qq42 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ V _)) (Tropic.Step.of_zero Mist.kit qq40 true qq398) :); have qq400 := (@Iff.mpr (Tropic.Good Mist.kit true true qq36)
     (Tropic.Good Mist.kit true true qq42) (Mist.Rule.eq_sign _ _ true qq331) qq399 :); have qq401 := (Tropic.Step.prod_sign Mist.kit qq36 qq21 qq37 (@Eq.refl ℝ qq37) true false qq400 qq363 :); have qq402 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq34) (Tropic.Good Mist.kit true true qq37) (Mist.Rule.eq_sign _ _ true qq330) qq401 :); have qq403 := (Tropic.Step.prod_sign _ _ _ qq35 rfl _ _ qq402 (Iff.mp qq126 qq135) :); have qq404 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq32) (Tropic.Good Mist.kit true true qq35) qq329 qq403 :); have qq405 := (@Iff.mpr (Tropic.Good Mist.kit true true qq28) (Tropic.Good Mist.kit true true qq30) qq157
     (Mist.Rule.bridge_nn qq30 qq32 true qq328 qq404) :); have qq406 := (Tropic.Step.prod_sign _ _ _ qq29 (Tropic.Op.divRow Mist.kit qq28 qq17) _ _ qq405 qq201 :); have qq407 := (@Iff.mpr (Tropic.Good Mist.kit true true qq10)
     (Tropic.Good Mist.kit true true qq29) (Mist.Rule.eq_sign _ _ true qq156) qq406 :); (Mist.Rule.bridge_pn qq10 qq11 false qq155 qq204 qq407 :) :); have qq410 := (Tropic.Step.prod_nz Mist.kit qq38 qq40 qq42 rfl qq397 qq409 :);
     have qq411 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit qq39 qq41) (Real.log qq42)) false (Mist.Rule.log_mul _ _ _ rfl qq410) :); have qq412 := (Tropic.Lin.ofGood _ _ _ qq13 _ _ _
     (@Tropic.spot_intro _ qq55 39 _ 121 rfl rfl) qq411 :); have qq413 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 121 34)) qq385 (Tropic.Pack.spot (Nat.pow 121 39)) qq412 :); have qq425 := (fun
     (qq414 : Tropic.Good Mist.kit true true qq38) => have qq415 := (Tropic.Step.prod_sign _ _ qq40 qq42 rfl _ false qq414 (@And.left _ _ (@Mist.Abs.basic _ _ V _)) :); have qq416 := (@Iff.mpr (Tropic.Good Mist.kit true true qq36)
     (Tropic.Good Mist.kit true true qq42) (Mist.Rule.eq_sign _ _ true qq331) qq415 :); have qq417 := (Tropic.Step.prod_sign Mist.kit qq36 qq21 qq37 (@Eq.refl ℝ qq37) true false qq416 qq363 :); have qq418 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq34) (Tropic.Good Mist.kit true true qq37) (Mist.Rule.eq_sign _ _ true qq330) qq417 :); have qq419 := (Tropic.Step.prod_sign _ _ _ qq35 rfl _ _ qq418 (Iff.mp qq126 qq135) :); have qq420 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq32) (Tropic.Good Mist.kit true true qq35) qq329 qq419 :); have qq421 := (@Iff.mpr (Tropic.Good Mist.kit true true qq28) (Tropic.Good Mist.kit true true qq30) qq157
     (Mist.Rule.bridge_nn qq30 qq32 true qq328 qq420) :); have qq422 := (Tropic.Step.prod_sign _ _ _ qq29 (Tropic.Op.divRow Mist.kit qq28 qq17) _ _ qq421 qq201 :); have qq423 := (@Iff.mpr (Tropic.Good Mist.kit true true qq10)
     (Tropic.Good Mist.kit true true qq29) (Mist.Rule.eq_sign _ _ true qq156) qq422 :); (Mist.Rule.bridge_pn qq10 qq11 false qq155 qq204 qq423 :) :); have qq426 := (Mist.Rule.bridge_lr qq38 qq26 false (@Iff.mp _ _
     (@Tropic.Op.leSub _ qq38 qq26) (@Mist.Ultra.num _ _ V qqi1 2 qq2)) qq425 :); have qq427 := (Tropic.Lin.ofGood _ _ true qq13 true _ _ (@Tropic.spot_intro _ qq55 41 _ 121 rfl rfl) qq426 :); have qq439 := (fun
     (qq428 : Tropic.Good Mist.kit true true qq40) => have qq429 := (Tropic.Step.prod_sign _ qq38 _ qq42 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ V _)) qq428 :); have qq430 := (@Iff.mpr (Tropic.Good Mist.kit true true qq36)
     (Tropic.Good Mist.kit true true qq42) (Mist.Rule.eq_sign _ _ true qq331) qq429 :); have qq431 := (Tropic.Step.prod_sign Mist.kit qq36 qq21 qq37 (@Eq.refl ℝ qq37) true false qq430 qq363 :); have qq432 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq34) (Tropic.Good Mist.kit true true qq37) (Mist.Rule.eq_sign _ _ true qq330) qq431 :); have qq433 := (Tropic.Step.prod_sign _ _ _ qq35 rfl _ _ qq432 (Iff.mp qq126 qq135) :); have qq434 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq32) (Tropic.Good Mist.kit true true qq35) qq329 qq433 :); have qq435 := (@Iff.mpr (Tropic.Good Mist.kit true true qq28) (Tropic.Good Mist.kit true true qq30) qq157
     (Mist.Rule.bridge_nn qq30 qq32 true qq328 qq434) :); have qq436 := (Tropic.Step.prod_sign _ _ _ qq29 (Tropic.Op.divRow Mist.kit qq28 qq17) _ _ qq435 qq201 :); have qq437 := (@Iff.mpr (Tropic.Good Mist.kit true true qq10)
     (Tropic.Good Mist.kit true true qq29) (Mist.Rule.eq_sign _ _ true qq156) qq436 :); (Mist.Rule.bridge_pn qq10 qq11 false qq155 qq204 qq437 :) :); have qq440 := (Mist.Rule.bridge_lr qq40 qq26 false (@Iff.mp _ _
     (@Tropic.Op.leSub _ qq40 qq26) (@Mist.Ultra.int _ _ V qqi1 a)) qq439 :); have qq441 := (Tropic.Lin.ofGood _ _ true qq13 true _ _ (@Tropic.spot_intro _ qq55 42 _ 121 rfl rfl) qq440 :); have qq442 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 41))) qq427 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 42))) qq441 :); have qq443 := (Tropic.Lin.plus _ _ _ _ _ qq361 _ (Tropic.Lin.plus _ _ _ _ _ qq413 _ qq442) :);
     (Tropic.Lin.finish Mist.kit qq55 true qq13 true (Tropic.Pack.spot (Nat.pow 121 2)) (@Tropic.spot_intro _ _ 2 _ 121 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 121 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 121 1)) 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 2)) (Tropic.Pack.spot (Nat.pow 121 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 121 4)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 121 5)) 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 4))))
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 121 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 121 1)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 121 7)) (Tropic.Pack.spot (Nat.pow 121 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 9)) (Tropic.Pack.spot
        (Nat.pow 121 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 11)) (Tropic.Pack.spot (Nat.pow 121 10)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 121 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 121 1)) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 13)) (Tropic.Pack.spot (Nat.pow 121 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 15)) (Tropic.Pack.spot (Nat.pow 121 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 121 17)) (Tropic.Pack.spot (Nat.pow 121 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 121 19)) (Tropic.Pack.spot (Nat.pow 121 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 21)) (Tropic.Pack.spot (Nat.pow 121 19)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 22)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 23)) (Tropic.Pack.spot
        (Nat.pow 121 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 24)))))
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 25))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 121 26)) (Tropic.Pack.spot (Nat.pow 121 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 28)) (Tropic.Pack.spot (Nat.pow 121 5)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 29))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 30)) (Tropic.Pack.spot (Nat.pow 121 31))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 121 29))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 31)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 32)) (Tropic.Pack.spot (Nat.pow 121 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 33)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 121 34)) (Tropic.Pack.spot (Nat.pow 121 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 33)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 28))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 35))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 36)) (Tropic.Pack.spot (Nat.pow 121 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 38))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 39)) (Tropic.Pack.spot (Nat.pow 121 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 38)))))
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 40)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 41))
        (Tropic.Pack.spot (Nat.pow 121 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 36)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 42)) (Tropic.Pack.spot (Nat.pow 121 18))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 121 37))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 20))) (Tropic.Pack.spot (Nat.pow 121 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 121 11))) (Tropic.Pack.spot (Nat.pow 121 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 121 23)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 26))) (Tropic.Pack.spot (Nat.pow 121 30)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 121 34))
        (Tropic.Pack.spot (Nat.pow 121 39))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 121 42))))))) (Tropic.Lin.plus _ _ _ _ _ qq347 _ qq443) 0
        (@Tropic.checked _ qq55 _ 121 rfl rfl) (Mist.Rule.bridge_s qq10 qq11 false qq155 qq325) :)
   exact Classical.byContradiction qq445)

variable (E : Model) (w : World)

def param (P) := E.T.x P / E.T.y P

@[simp] lemma param_zero : E.param 0 = 0 := by simp [param]
@[simp] lemma param_neg (P) : E.param (-P) = -E.param P := by simp [param,div_neg]

section

variable [Mist.Ultra w.v]

lemma v_param {P} (hp : E.rho w P < 1) : w.v (E.param P) = E.rho w P := by
  rcases eq_or_ne P 0 with rfl|ne
  · simp
  unfold param; (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 let q2 := DFunLike.coe (World.v w) (Theta.x E.T P / Theta.y E.T P)
                 let q3 := rho E w P
                 let q4 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
                 let q5 := Tropic.Op.pow Mist.kit q3 2
                 let q6 := Tropic.Step.one Mist.kit
                 let q7 := DFunLike.coe (World.v w) (Theta.x E.T P)
                 let q8 := Tropic.Op.sup Mist.kit q6 q7
                 let q9 := Real.log q8
                 let q10 := Tropic.Op.mul Mist.kit q5 q8
                 let q11 := Tropic.Op.pow Mist.kit q3 3
                 let q12 := DFunLike.coe (World.v w) (Theta.y E.T P)
                 let q13 := Tropic.Op.sup Mist.kit q6 q12
                 let q14 := Real.log q13
                 let q15 := Tropic.Op.mul Mist.kit q11 q13
                 let q16 := Tropic.Op.div Mist.kit q7 q12
                 let q17 := Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3)
                 let q18 : (Tropic.Basis Mist.kit) := { base := 51, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                          Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit q9 (Real.log q7)) fun h => Real.log q7)))
                                                          (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q5) q9) fun h => Tropic.Op.sub Mist.kit
                                                          (Tropic.Op.add Mist.kit (Real.log q5) q9) (Real.log q10))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log q10) fun h => Real.log q6) (Tropic.fork Mist.kit 11
                                                          (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit q14 (Real.log q12))))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13 (fun h => Real.log q12)
                   (Tropic.fork Mist.kit 14 (fun h => q14) fun h => Tropic.Op.add Mist.kit (Real.log q11) q14)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) q14) (Real.log q15))
                   (Tropic.fork Mist.kit 17 (fun h => Real.log q15) fun h => Real.log (Tropic.Op.inv Mist.kit q12)))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 20 (fun h =>
                   Tropic.Op.add Mist.kit (Real.log q7) (Real.log (Tropic.Op.inv Mist.kit q12))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log (Tropic.Op.inv Mist.kit q12))) (Real.log q16)))
                   (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Real.log q16) fun h => Tropic.Op.sub Mist.kit q9 (Real.log q6)) (Tropic.fork Mist.kit 24 (fun h => q17) fun h => Tropic.Op.sub Mist.kit q14 (Real.log q6))))) }
                 have q19 := Tropic.spot_intro Mist.kit q18 3 (Real.log q5) 51 rfl rfl
                 have q20 := Tropic.spot_intro Mist.kit q18 1 (Real.log q3) 51 rfl rfl
                 have q21 := Tropic.Lin.rscale _ _ _ _ q19 _ _ q20 _ _ (Mist.Rule.log_pow q3 2)
                 have q22 := Tropic.spot_intro Mist.kit q18 5 (Real.log q7) 51 rfl rfl
                 have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q18 4 _ 51 rfl rfl) _ _ q22 _ _ (Tropic.spot_intro Mist.kit q18 6 q9 51 rfl rfl) (Tropic.Op.subRow Mist.kit q9 (Real.log q7))
                 have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q23
                 have q25 := Tropic.spot_intro Mist.kit q18 2 (Real.log q2) 51 rfl rfl
                 have q26 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
                 have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 0 q4 51 rfl rfl) _ _ q20 _ _ q25 q26
                 have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q18 _ _ q19 q9 _ (Tropic.spot_intro Mist.kit q18 6 q9 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 7 _ 51 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q18 _
                   (@Tropic.Lin.radd _ q18 _ _ (@Tropic.spot_intro _ q18 8 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 9 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 7 _ 51 rfl rfl) (@Tropic.Op.subRow _ _ _)))
                 have q29 := Tropic.spot_intro Mist.kit q18 11 (Real.log q11) 51 rfl rfl
                 have q30 := Tropic.Lin.rscale _ _ _ _ q29 _ _ q20 _ _ (Mist.Rule.log_pow q3 3)
                 have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q18 _ _ (@Tropic.spot_intro _ q18 9 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 10 _ 51 rfl rfl) (@Mist.Rule.eq_log q10 q6 (@rho_x E w qi1 P ne))) _ q30
                 have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q24) _ (Tropic.Lin.rzPlus _ _ _ q28 _ q31)
                 have q33 := Tropic.spot_intro Mist.kit q18 13 (Real.log q12) 51 rfl rfl
                 have q34 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q18 12 _ 51 rfl rfl) _ _ q33 _ _ (Tropic.spot_intro Mist.kit q18 14 q14 51 rfl rfl) (Tropic.Op.subRow Mist.kit q14 (Real.log q12))
                 have q35 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q18 _ _ q29 q14 _ (Tropic.spot_intro Mist.kit q18 14 q14 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 15 _ 51 rfl rfl) rfl)
                 have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q34) _ q35
                 have q37 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q18 _ _ (@Tropic.spot_intro _ q18 17 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 10 _ 51 rfl rfl) (@Mist.Rule.eq_log q15 q6 (@rho_y E w qi1 P ne)))
                 have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q18 _ _ (@Tropic.spot_intro _ q18 16 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 17 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 15 _ 51 rfl rfl)
                   (@Tropic.Op.subRow _ _ _)) _ q37
                 have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q18 _ _ (@Tropic.spot_intro _ q18 18 _ 51 rfl rfl) _ _ q33 _ _ (@Tropic.spot_intro _ q18 19 _ 51 rfl rfl) (@Mist.Rule.log_inv q12)) _ (@Tropic.Lin.rzNeg _ q18 _
                   (@Tropic.Lin.radd _ q18 _ _ q22 _ _ (@Tropic.spot_intro _ q18 18 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 20 _ 51 rfl rfl) rfl))
                 have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q18 _ _ (@Tropic.spot_intro _ q18 21 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 22 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 20 _ 51 rfl rfl)
                   (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.req _ q18 _ _ q25 _ _ (@Tropic.spot_intro _ q18 22 _ 51 rfl rfl) (@Mist.Rule.eq_log q2 q16 (@Mist.Abs.div _ _ _ _ _)))
                 have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q36 _ q38) _ (Tropic.Lin.rzPlus _ _ _ q39 _ q40)
                 have q42 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q41)
                 have q43 := Tropic.spot_intro Mist.kit q18 19 (Tropic.Step.zero Mist.kit) 51 rfl rfl
                 have q44 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                 have q46 := Tropic.spot_intro Mist.kit q18 10 (Real.log q6) 51 rfl rfl
                 have q47 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q18 23 _ 51 rfl rfl) _ _ q46 _ _ (Tropic.spot_intro Mist.kit q18 6 q9 51 rfl rfl) (Tropic.Op.subRow Mist.kit q9 (Real.log q6))
                 have q48 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro Mist.kit q18 6 q9 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 7 _ 51 rfl rfl) rfl
                 have q49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ (Tropic.Lin.rzPlus _ _ _ q47 _ q48)
                 have q50 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q3)
                 have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 24 q17 51 rfl rfl) _ _ q20 _ _ q46 q50
                 have q52 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q51) 2
                 have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q18 _ _ (@Tropic.spot_intro _ q18 9 _ 51 rfl rfl) _ _ q46 (@Mist.Rule.eq_log q10 q6 (@rho_x E w qi1 P ne))) _ q52
                 have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q18 _ (@Tropic.Lin.radd _ q18 _ _ (@Tropic.spot_intro _ q18 8 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 9 _ 51 rfl rfl) _ _
                   (@Tropic.spot_intro _ q18 7 _ 51 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q53
                 have q55 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q49 _ q54)
                 have q56 := Tropic.Step.of_zero Mist.kit (Real.log q6) true Real.log_one
                 have q57 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q46 q56) 2
                 have q61 := fun (q59 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q3)) => @Iff.mp (q3 < 1) _ (Tropic.Op.ltNot Mist.kit q3 q6) hp (@Iff.mpr _ _ (@Tropic.Op.leSub _ q6 q3) q59)
                 have q62 := Mist.Rule.eq_sign q10 q6 true (@rho_x E _ qi1 _ ne)
                 have q64 := Mist.Rule.bridge_nn q8 q7 false (Tropic.Op.maxY Mist.kit q6 q7) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                 have q68 := fun (q63 : ¬Tropic.Good Mist.kit true false q5) => have q65 := (Tropic.Step.prod_sign _ _ _ _ rfl true false (Tropic.Step.sign_cover _ _ q63) q64 :); have q66 := (@Iff.mp (Tropic.Good Mist.kit true true q10)
                   (Tropic.Good Mist.kit true true q6) q62 q65 :); (Mist.Rule.bridge_pn q6 q3 false q61 (@And.left _ _ (@rho_basic E w P)) q66 :)
                 have q72 := fun (q58 : Tropic.Good Mist.kit true true q8) => have q69 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q68) q58 :); have q70 := (@Iff.mp (Tropic.Good Mist.kit true true q10)
                   (Tropic.Good Mist.kit true true q6) q62 q69 :); (Mist.Rule.bridge_pn q6 q3 false q61 (@And.left _ _ (@rho_basic E w P)) q70 :)
                 have q78 := fun (q75 : Tropic.Good Mist.kit false false q10) => have q76 := (@Iff.mp (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true q6) q62 (Tropic.Step.of_zero _ _ true q75) :);
                   (Mist.Rule.bridge_pn q6 q3 false q61 (And.left (rho_basic E w P)) q76 :)
                 have q79 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) q9) (Real.log q10)) false (Mist.Rule.log_mul _ _ _ rfl q78)
                 have q80 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro _ q18 8 _ 51 rfl rfl) q79
                 have q84 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q3 q11 1 rfl false) (And.left (rho_basic E w P))
                 have q91 := fun (q83 : Tropic.Good Mist.kit true true q3) => have q85 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q3 q11 1 rfl true) q83 :); have q86 := (@Iff.mp (Tropic.Good Mist.kit false false q11)
                   (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q11 2 rfl) (Tropic.Step.sign_zero _ _ q84 q85) :); have q87 := (@Iff.mpr (Tropic.Good Mist.kit false false q5)
                   (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q5 1 rfl) q86 :); have q88 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl ℝ q10) q87 :); have q89 := (@Iff.mp (Tropic.Good Mist.kit true true q10)
                   (Tropic.Good Mist.kit true true q6) q62 (Tropic.Step.of_zero _ _ true q88) :); (Mist.Rule.bridge_pn q6 q3 false q61 (And.left (rho_basic E w P)) q89 :)
                 have q93 := fun (q45 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q8 q6)) => have q73 := (Mist.Rule.bridge_lr q8 q6 false (Tropic.Step.of_zero _ _ true q45) q72 :);
                   have q74 := (Tropic.Lin.ofGood _ _ true q17 true _ _ (@Tropic.spot_intro _ q18 23 _ 51 rfl rfl) q73 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23))) q74 (Tropic.Pack.spot
                   (Nat.pow 51 8)) q80 :); have q82 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q55 _ q57) _ q81 :);
                   (Tropic.Lin.finish Mist.kit q18 true q17 true (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.spot_intro Mist.kit q18 24 q17 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot
                      (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10)))) (Tropic.Pack.times (Tropic.Pack.swap
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10))))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 51 10))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23))) (Tropic.Pack.spot (Nat.pow 51 8)))) q82 1 (@Tropic.checked _ q18 _ 51 rfl rfl)
                      (Mist.Rule.bridge_s q6 q3 false q61 q91) :)
                 have q94 := Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp _ _ _ q93)
                 have q95 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q9 (Real.log q7)) true q94
                 have q96 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro _ q18 4 _ 51 rfl rfl) q95
                 have q97 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 19)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q43 q44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))) q96
                 have q99 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q18 25 _ 51 rfl rfl) _ _ q46 _ _ (Tropic.spot_intro Mist.kit q18 14 q14 51 rfl rfl) (Tropic.Op.subRow Mist.kit q14 (Real.log q6))
                 have q100 := Tropic.Lin.radd _ _ _ _ q29 _ _ (Tropic.spot_intro Mist.kit q18 14 q14 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 15 _ 51 rfl rfl) rfl
                 have q101 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q30) _ (Tropic.Lin.rzPlus _ _ _ q99 _ q100)
                 have q102 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q18 _ _ (@Tropic.spot_intro _ q18 17 _ 51 rfl rfl) _ _ q46 (@Mist.Rule.eq_log q15 q6 (@rho_y E w qi1 P ne))) _ (@Tropic.Lin.rzTimes _ q18 _
                   (Tropic.Lin.rzNeg _ _ _ q51) 3)
                 have q103 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q18 _ (@Tropic.Lin.radd _ q18 _ _ (@Tropic.spot_intro _ q18 16 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 17 _ 51 rfl rfl) _ _
                   (@Tropic.spot_intro _ q18 15 _ 51 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q102
                 have q104 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q101 _ q103)
                 have q105 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q46 q56) 3
                 have q108 := fun (q106 : Tropic.Good Mist.kit true true q13) => Mist.Rule.bridge_pn q6 q3 false q61 (And.left (rho_basic E w P)) (@Iff.mp _ _ (@Mist.Rule.eq_sign q15 q6 _ (@rho_y E w qi1 P ne))
                   (@Tropic.Step.prod_sign _ q11 q13 q15 rfl _ _ q84 q106))
                 have q116 := fun (q111 : Tropic.Good Mist.kit false false q11) => have q112 := (@Iff.mpr (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q5 1 rfl)
                   (@Iff.mp _ _ (Tropic.Step.pow_zero_link Mist.kit q3 q11 2 rfl) q111) :); have q113 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl ℝ q10) q112 :); have q114 := (@Iff.mp (Tropic.Good Mist.kit true true q10)
                   (Tropic.Good Mist.kit true true q6) q62 (Tropic.Step.of_zero _ _ true q113) :); (Mist.Rule.bridge_pn q6 q3 false q61 (And.left (rho_basic E w P)) q114 :)
                 have q118 := Mist.Rule.eq_sign q15 q6 true (@rho_y E _ qi1 _ ne)
                 have q122 := fun (q117 : Tropic.Good Mist.kit false false q13) => have q119 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ q84 (Tropic.Step.of_zero _ _ true q117) :); have q120 := (@Iff.mp (Tropic.Good Mist.kit true true q15)
                   (Tropic.Good Mist.kit true true q6) q118 q119 :); (Mist.Rule.bridge_pn q6 q3 false q61 (And.left (rho_basic E w P)) q120 :)
                 have q123 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q116 q122)
                 have q124 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) q14) (Real.log q15)) false q123
                 have q125 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro _ q18 16 _ 51 rfl rfl) q124
                 have q129 := fun (q98 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q13 q6)) => have q109 := (Mist.Rule.bridge_lr q13 q6 false (Tropic.Step.of_zero _ _ true q98) q108 :);
                   have q110 := (Tropic.Lin.ofGood _ _ true q17 true _ _ (@Tropic.spot_intro _ q18 25 _ 51 rfl rfl) q109 :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 25))) q110 (Tropic.Pack.spot
                   (Nat.pow 51 16)) q125 :); have q127 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q104 _ q105) _ q126 :);
                   (Tropic.Lin.finish Mist.kit q18 true q17 true (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.spot_intro Mist.kit q18 24 q17 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 1)) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 51 25)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot
                      (Nat.pow 51 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 17)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10)))) (Tropic.Pack.times (Tropic.Pack.swap
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10))))) 3)))) (Tropic.Pack.times (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 51 10))) 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 25))) (Tropic.Pack.spot (Nat.pow 51 16)))) q127 2 (@Tropic.checked _ q18 _ 51 rfl rfl)
                      (Mist.Rule.bridge_s q6 q3 false q61 q91) :)
                 have q130 := Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp _ _ _ q129)
                 have q131 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q14 (Real.log q12)) false q130
                 have q132 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro _ q18 12 _ 51 rfl rfl) q131
                 have q133 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 8)) (@Tropic.Lin.ofGood _ q18 _ q4 _ _ _ (@Tropic.spot_intro _ q18 8 _ 51 rfl rfl) q79) (Tropic.Pack.spot (Nat.pow 51 12)) q132
                 have q135 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzPlus _ q18 _ (@Tropic.Lin.rzPlus _ q18 _ (Tropic.Lin.rzNeg _ _ _ q21) _ (@Tropic.Lin.rzPlus _ q18 _ q23 _ q48)) _ q54)
                 have q136 := Tropic.Lin.plus _ _ _ _ _ q135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q46 q56)
                 have q138 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))) (@Tropic.Lin.ofGood _ q18 _ q17 _ _ _ (@Tropic.spot_intro _ q18 4 _ 51 rfl rfl) q95) (Tropic.Pack.spot (Nat.pow 51 8)) q80
                 have q141 := fun (q134 : Tropic.Good Mist.kit false false q7) => have q137 := (Tropic.Step.of_zero Mist.kit (Real.log q7) true (Mist.Rule.log_z _ q134) :); have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q22 q137) _ q138 :);
                   (Tropic.Lin.finish Mist.kit q18 true q17 true (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.spot_intro Mist.kit q18 24 q17 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 51 4)) (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot
                      (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10)))) (Tropic.Pack.times (Tropic.Pack.swap
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10))))) 2)))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 51 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.spot (Nat.pow 51 8)))))
                      (Tropic.Lin.plus _ _ _ _ _ q136 _ q139) 1 (@Tropic.checked _ q18 _ 51 rfl rfl) (Mist.Rule.bridge_s q6 q3 false q61 q91) :)
                 have q143 := Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp _ _ _ q129)
                 have q144 := Tropic.Step.inv_good Mist.kit q12 (Tropic.Op.inv Mist.kit q12) rfl true true
                 have q149 := fun (q142 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit q12)) => have q145 := (Mist.Rule.bridge_nn q13 q12 true q143 (Iff.mp q144 (Tropic.Step.of_zero _ _ true q142)) :);
                   have q146 := (Tropic.Step.prod_sign _ _ _ _ rfl _ true q84 q145 :); have q147 := (@Iff.mp (Tropic.Good Mist.kit true true q15) (Tropic.Good Mist.kit true true q6) q118 q146 :);
                   (Mist.Rule.bridge_pn q6 q3 false q61 (And.left (rho_basic E w P)) q147 :)
                 have q150 := Tropic.Step.prod_nz Mist.kit q7 (Tropic.Op.inv Mist.kit q12) q16 (Tropic.Op.divRow Mist.kit q7 q12) q141 q149
                 have q151 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q7 q12) q150
                 have q152 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log (Tropic.Op.inv Mist.kit q12))) (Real.log q16)) true q151
                 have q153 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro _ q18 21 _ 51 rfl rfl) q152
                 have q154 := Tropic.spot_intro Mist.kit q18 16 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) q14) (Real.log q15)) 51 rfl rfl
                 have q155 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) q14) (Real.log q15)) true q123
                 have q156 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q154 q155) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))) q153
                 have q157 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q42 _ q97) _ (Tropic.Lin.plus _ _ _ _ _ q133 _ q156)
                 let q159 := Tropic.Op.sub Mist.kit q2 q3
                 have q162 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q18 _ (@Tropic.Lin.req _ q18 _ _ (@Tropic.spot_intro _ q18 9 _ 51 rfl rfl) _ _ q46 (@Mist.Rule.eq_log q10 q6 (@rho_x E _ qi1 _ ne)))) _ (Tropic.Lin.rzNeg _ _ _ q30)
                 have q163 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q18 _ (@Tropic.Lin.rzNeg _ q18 _ q48) _ (@Tropic.Lin.radd _ q18 _ _ (@Tropic.spot_intro _ q18 8 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 9 _ 51 rfl rfl) _ _
                   (@Tropic.spot_intro _ q18 7 _ 51 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q162
                 have q164 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q18 _ (@Tropic.Lin.rzNeg _ q18 _ q27) _ (@Tropic.Lin.rzPlus _ q18 _ q21 _ (@Tropic.Lin.rzNeg _ q18 _ q23))) _ q163
                 have q165 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q18 _ (@Tropic.Lin.radd _ q18 _ _ q154 _ _ (@Tropic.spot_intro _ q18 17 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 15 _ 51 rfl rfl) (@Tropic.Op.subRow _ _ _))) _
                   (@Tropic.Lin.req _ q18 _ _ (@Tropic.spot_intro _ q18 17 _ 51 rfl rfl) _ _ q46 (@Mist.Rule.eq_log q15 q6 (@rho_y E _ qi1 _ ne)))
                 have q166 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q18 _ q34 _ q100) _ q165
                 have q167 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q18 _ (@Tropic.Lin.radd _ q18 _ _ (@Tropic.spot_intro _ q18 18 _ 51 rfl rfl) _ _ q33 _ _ q43 (@Mist.Rule.log_inv q12))) _ (@Tropic.Lin.radd _ q18 _ _ q22 _ _
                   (@Tropic.spot_intro _ q18 18 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 20 _ 51 rfl rfl) rfl)
                 have q168 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q18 _ _ q25 _ _ (@Tropic.spot_intro _ q18 22 _ 51 rfl rfl) (@Mist.Rule.eq_log q2 q16 (@Mist.Abs.div _ _ _ _ _)))
                 have q169 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q18 _ (@Tropic.Lin.radd _ q18 _ _ (@Tropic.spot_intro _ q18 21 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q18 22 _ 51 rfl rfl) _ _
                   (@Tropic.spot_intro _ q18 20 _ 51 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q168
                 have q170 := Tropic.Lin.rzPlus _ _ _ q166 _ (Tropic.Lin.rzPlus _ _ _ q167 _ q169)
                 have q171 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q164 _ q170)
                 have q172 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                 have q173 := Tropic.spot_intro Mist.kit q18 4 (Tropic.Op.sub Mist.kit q9 (Real.log q7)) 51 rfl rfl
                 have q174 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q9 (Real.log q7)) false q94
                 have q175 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q43 q172) (Tropic.Pack.spot (Nat.pow 51 4)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q173 q174)
                 have q176 := Tropic.spot_intro Mist.kit q18 8 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) q9) (Real.log q10)) 51 rfl rfl
                 have q177 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) q9) (Real.log q10)) true (Mist.Rule.log_mul _ _ _ rfl q78)
                 have q178 := Tropic.spot_intro Mist.kit q18 12 (Tropic.Op.sub Mist.kit q14 (Real.log q12)) 51 rfl rfl
                 have q179 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q14 (Real.log q12)) true q130
                 have q180 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q176 q177) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12)))
                   (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q178 q179)
                 have q181 := Tropic.spot_intro Mist.kit q18 21 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log (Tropic.Op.inv Mist.kit q12))) (Real.log q16)) 51 rfl rfl
                 have q182 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log (Tropic.Op.inv Mist.kit q12))) (Real.log q16)) false q151
                 have q183 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q154 q124) (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q181 q182)
                 have q184 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q171 _ q175) _ (Tropic.Lin.plus _ _ _ _ _ q180 _ q183)
                 have q186 := fun (q161 : ¬Tropic.Good Mist.kit true true q4) => Tropic.Lin.finish Mist.kit q18 true q4 true (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.spot_intro Mist.kit q18 0 q4 51 rfl rfl) (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 51 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 1)) 2)))
                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 4)) (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                   (Nat.pow 51 1)) 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 12)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 51 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))))) (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 18)) (Tropic.Pack.spot (Nat.pow 51 13)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.spot (Nat.pow 51 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 20)))))
                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 20))))) (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.spot (Nat.pow 51 4))))
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot
                   (Nat.pow 51 21))))) q184 0 (@Tropic.checked _ q18 _ 51 rfl rfl) q161
                 have q188 := fun (q160 : ¬Tropic.Good Mist.kit true true q159) => Mist.Rule.bridge_s _ _ false q160 q91 (Classical.byContradiction q186)
                 have q193 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Theta.x E.T P)
                 have q194 := Tropic.Step.inv_good Mist.kit q12 (Tropic.Op.inv Mist.kit q12) rfl true false
                 have q195 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Theta.y E.T P)
                 have q196 := Tropic.Step.prod_sign Mist.kit q7 (Tropic.Op.inv Mist.kit q12) q16 (Tropic.Op.divRow Mist.kit q7 q12) false false (And.left q193) (Iff.mpr q194 (And.left q195))
                 have q197 := @Mist.Abs.div ℂ Complex.instField (World.v w) (Theta.x E.T P) (Theta.y E.T P)
                 have q200 := fun (q192 : Tropic.Good Mist.kit true true q2) => have q198 := (@Iff.mp (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q16) (Mist.Rule.eq_sign _ _ true q197) q192 :);
                   (Tropic.Step.prod_nz Mist.kit q7 (Tropic.Op.inv Mist.kit q12) q16 (Tropic.Op.divRow Mist.kit q7 q12) q141 q149 (Tropic.Step.sign_zero _ _ q196 q198) :)
                 have q202 := fun (q1 : ¬q2 = q3) => have q191 := (fun (q158 : Tropic.Good Mist.kit true false q159) => have q189 := (Tropic.Step.sign_zero _ _ q158 (Classical.byContradiction q188) :); have q190 := (@Iff.mpr _
                   (Tropic.Good Mist.kit false false q159) (Tropic.Op.eqSub Mist.kit q2 q3) q189 :); (q1 q190 :) :);
                   (Tropic.Lin.finish Mist.kit q18 true q4 false (Tropic.Pack.spot (Nat.pow 51 0)) (@Tropic.spot_intro _ _ 0 _ 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 4))
                      (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot
                      (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 51 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                      (Nat.pow 51 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 1)) 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 51 12)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11))
                      (Tropic.Pack.spot (Nat.pow 51 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 17)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10))))))) (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 18)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19)))) (Tropic.Pack.swap (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.spot (Nat.pow 51 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 51 21)) (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22))))))))
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 12)))
                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))))) q157 0 (@Tropic.checked _ q18 _ 51 rfl rfl)
                      (Mist.Rule.bridge_sr q2 q3 false q191 q200) :)
                 exact Classical.byContradiction q202)

set_option maxHeartbeats 4000000 in
lemma param_add {P Q} {r : ℝ} (hp : E.rho w P ≤ r) (hq : E.rho w Q ≤ r) (hr : r < 1) :
    w.v (E.param P + E.param Q - E.param (P+Q)) ≤ r^5 := by
  have hr0 := (E.rho_nonneg w P).trans hp
  rcases eq_or_ne P 0 with rfl|np
  · simpa using pow_nonneg hr0 5
  rcases eq_or_ne Q 0 with rfl|nq
  · simpa using pow_nonneg hr0 5
  rcases eq_or_ne (P+Q) 0 with e|ne
  · rw [e,eq_neg_of_add_eq_zero_left e]
    simpa using pow_nonneg hr0 5
  have bounds {S} (h : E.rho w S ≤ r) (n : S ≠ 0) :
      1 ≤ r^2 * w.v (E.T.x S) ∧ w.v (E.T.y S)^2 = w.v (E.T.x S)^3 := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := DFunLike.coe (World.v w) (Theta.x E.T S)
     let q3 := DFunLike.coe (World.v w) (Theta.y E.T S)
     let q4 : ℝ := Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit r 2) q2
     let q5 := Real.log q4
     let q6 : ℝ := Tropic.Step.one Mist.kit
     let q7 : ℝ := Tropic.Op.sub Mist.kit (Real.log q6) q5
     let q8 := rho E w S
     let q9 : ℝ := Tropic.Op.pow Mist.kit q8 2
     let q10 : ℝ := Tropic.Op.sup Mist.kit q6 q2
     let q11 := Real.log q10
     let q12 : ℝ := Tropic.Op.sub Mist.kit q11 (Real.log q2)
     let q13 : ℝ := Tropic.Op.mul Mist.kit q9 q10
     let q14 : ℝ := Tropic.Op.sub Mist.kit (Real.log q6) (Real.log r)
     let q15 : ℝ := Tropic.Op.pow Mist.kit q3 2
     let q16 := Real.log q15
     let q17 : ℝ := Tropic.Op.pow Mist.kit q8 3
     let q18 : ℝ := Tropic.Op.sup Mist.kit q6 q3
     let q19 := Real.log q18
     let q20 : ℝ := Tropic.Op.mul Mist.kit q17 q18
     let q21 : ℝ := Tropic.Op.pow Mist.kit q2 3
     let q22 : ℝ := Tropic.Op.sub Mist.kit q16 (Real.log q21)
     let q23 : (Tropic.Basis Mist.kit) := { base := 95, env := Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit r 2)) (Tropic.fork Mist.kit 1
                                              (fun h => Real.log r) fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit r 2)) (Real.log q2)) fun h =>
                                              Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit r 2)) (Real.log q2)) q5) (Tropic.fork Mist.kit 5 (fun h => q5) fun h => q7))) (Tropic.fork Mist.kit 9
                                              (Tropic.fork Mist.kit 7 (fun h => Real.log q6) (Tropic.fork Mist.kit 8 (fun h => Real.log q9) fun h => Real.log q8)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q12) fun h =>
                                              q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log q9) q11) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q11) (Real.log q13)))))
                                              (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 14 (fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log r)) fun h =>
       q14)) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit q11 (Real.log q6)) fun h => q16) (Tropic.fork Mist.kit 19 (fun h => Real.log q3) fun h => Real.log q17))) (Tropic.fork Mist.kit 24
       (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.sub Mist.kit q19 (Real.log q3)) fun h => q19) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.add Mist.kit (Real.log q17) q19) fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q17) q19) (Real.log q20))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q20) fun h => Tropic.Op.sub Mist.kit q19 (Real.log q6)) (Tropic.fork Mist.kit 27 (fun h =>
       Real.log q21) fun h => q22)))) }
     have q24 := Tropic.spot_intro Mist.kit q23 0 (Real.log (Tropic.Op.pow Mist.kit r 2)) 95 rfl rfl
     have q25 := Tropic.spot_intro Mist.kit q23 1 (Real.log r) 95 rfl rfl
     have q26 := Tropic.Lin.rscale _ _ _ _ q24 _ _ q25 _ _ (Mist.Rule.log_pow r 2)
     have q27 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q23 _ _ q24 _ _ (@Tropic.spot_intro _ q23 2 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 3 _ 95 rfl rfl) rfl)
     have q28 := Tropic.spot_intro Mist.kit q23 7 (Real.log q6) 95 rfl rfl
     have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q23 6 q7 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q23 5 q5 95 rfl rfl) _ _ q28 (Tropic.Op.subRow Mist.kit (Real.log q6) q5)
     have q30 := Tropic.spot_intro Mist.kit q23 8 (Real.log q9) 95 rfl rfl
     have q31 := Tropic.spot_intro Mist.kit q23 9 (Real.log q8) 95 rfl rfl
     have q32 := Tropic.Lin.rscale _ _ _ _ q30 _ _ q31 _ _ (Mist.Rule.log_pow q8 2)
     have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) _ (Tropic.Lin.rzNeg _ _ _ q32)
     have q34 := Tropic.spot_intro Mist.kit q23 4 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit r 2)) (Real.log q2)) q5) 95 rfl rfl
     have q35 := Tropic.spot_intro Mist.kit q23 3 (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit r 2)) (Real.log q2)) 95 rfl rfl
     have q36 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit r 2)) (Real.log q2)) q5
     have q37 := Tropic.Lin.radd _ _ _ _ q34 _ _ (Tropic.spot_intro Mist.kit q23 5 q5 95 rfl rfl) _ _ q35 q36
     have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27) _ (Tropic.Lin.rzPlus _ _ _ q37 _ q33)
     have q39 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q23 14 _ 95 rfl rfl) _ _ q28 (Mist.Rule.eq_log q13 q6 (@rho_x E _ qi1 _ n))
     have q40 := Tropic.spot_intro Mist.kit q23 15 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log r)) 95 rfl rfl
     have q41 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log r)
     have q42 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q40 _ _ q25 _ _ q31 q41) 2
     have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q23 _ (@Tropic.Lin.radd _ q23 _ _ (@Tropic.spot_intro _ q23 13 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 14 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 12 _ 95 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ (Tropic.Lin.rzPlus _ _ _ q39 _ q42)
     have q44 := Tropic.spot_intro Mist.kit q23 2 (Real.log q2) 95 rfl rfl
     have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q23 10 q12 95 rfl rfl) _ _ q44 _ _ (Tropic.spot_intro Mist.kit q23 11 q11 95 rfl rfl) (Tropic.Op.subRow Mist.kit q11 (Real.log q2))
     have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.radd _ q23 _ _ q30 q11 _ (Tropic.spot_intro Mist.kit q23 11 q11 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 12 _ 95 rfl rfl) rfl)
     have q47 := Tropic.Lin.rzPlus _ _ _ q38 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q43)
     have q52 := fun (q49 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 r)) => have q50 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 r)) (Tropic.Op.leSub Mist.kit q6 r) q49 :);
       (@Iff.mp (r < 1) _ (Tropic.Op.ltNot Mist.kit r q6) hr q50 :)
     have q54 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 r)) (Tropic.Op.leSub Mist.kit q8 r) h
     have q56 := fun (q53 : ¬Tropic.Good Mist.kit true false r) => Mist.Rule.bridge_np q8 r true q54 q53 (And.left (rho_basic E w S))
     have q57 := Mist.Rule.eq_sign q13 q6 true (@rho_x E _ qi1 _ n)
     have q58 := Tropic.Step.pow_zero_link Mist.kit r (Tropic.Op.pow Mist.kit r 2) 1 rfl
     have q62 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q8 q17 1 rfl false) (And.left (rho_basic E w S))
     have q68 := fun (q48 : Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit r 2)) => have q59 := (@Iff.mp (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit r 2)) (Tropic.Good Mist.kit false false r) q58 q48 :);
       have q60 := (Mist.Rule.bridge_nn q8 r true q54 (Tropic.Step.of_zero Mist.kit r true q59) :); have q61 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q8 q17 1 rfl true) q60 :); have q63 := (@Iff.mp (Tropic.Good Mist.kit false false q17)
       (Tropic.Good Mist.kit false false q8) (Tropic.Step.pow_zero_link Mist.kit q8 q17 2 rfl) (Tropic.Step.sign_zero _ _ q62 q61) :); have q64 := (@Iff.mpr (Tropic.Good Mist.kit false false q9) (Tropic.Good Mist.kit false false q8)
       (Tropic.Step.pow_zero_link Mist.kit q8 q9 1 rfl) q63 :); have q65 := (Tropic.Step.prod_left Mist.kit q9 q10 q13 (@Eq.refl ℝ q13) q64 :); have q66 := (@Iff.mp (Tropic.Good Mist.kit true true q13)
       (Tropic.Good Mist.kit true true q6) q57 (Tropic.Step.of_zero Mist.kit q13 true q65) :); (Mist.Rule.bridge_pn q6 r false q52 (Classical.byContradiction q56) q66 :)
     have q70 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q23 17 _ 95 rfl rfl) _ _ q28 _ _ (Tropic.spot_intro Mist.kit q23 11 q11 95 rfl rfl) (Tropic.Op.subRow Mist.kit q11 (Real.log q6))
     have q71 := Tropic.Lin.rzPlus _ _ _ q70 _ (Tropic.Lin.rzNeg _ _ _ q45)
     have q74 := Tropic.Step.of_zero Mist.kit (Real.log q6) true Real.log_one
     let q76 : ℝ := Tropic.Op.sub Mist.kit q10 q6
     have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q23 _ (@Tropic.Lin.radd _ q23 _ _ (@Tropic.spot_intro _ q23 13 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 14 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 12 _ 95 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q39
     have q78 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log r)
     have q79 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q23 16 q14 95 rfl rfl) _ _ q25 _ _ q28 q78
     have q80 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q79) 2
     have q81 := Tropic.Lin.rzPlus _ _ _ q77 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q80)
     have q82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q23 _ (Tropic.Lin.rzNeg _ _ _ q32) _ q46) _ q81
     have q88 := Mist.Rule.bridge_nn q10 q2 false (Tropic.Op.maxY Mist.kit q6 q2) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q92 := fun (q87 : ¬Tropic.Good Mist.kit true false q9) => have q89 := (Tropic.Step.prod_sign _ _ _ _ rfl true false (Tropic.Step.sign_cover _ _ q87) q88 :); have q90 := (@Iff.mp (Tropic.Good Mist.kit true true q13)
       (Tropic.Good Mist.kit true true q6) q57 q89 :); (Mist.Rule.bridge_pn q6 r false q52 (Classical.byContradiction q56) q90 :)
     have q96 := fun (q86 : Tropic.Good Mist.kit true true q10) => have q93 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q92) q86 :); have q94 := (@Iff.mp (Tropic.Good Mist.kit true true q13)
       (Tropic.Good Mist.kit true true q6) q57 q93 :); (Mist.Rule.bridge_pn q6 r false q52 (Classical.byContradiction q56) q94 :)
     have q102 := fun (q99 : Tropic.Good Mist.kit false false q13) => have q100 := (@Iff.mp (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q6) q57 (Tropic.Step.of_zero Mist.kit q13 true q99) :);
       (Mist.Rule.bridge_pn q6 r false q52 (Classical.byContradiction q56) q100 :)
     have q103 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q11) (Real.log q13)) false (Mist.Rule.log_mul _ _ _ rfl q102)
     have q104 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro _ q23 13 _ 95 rfl rfl) q103
     have q112 := fun (q105 : Tropic.Good Mist.kit true true q8) => have q106 := (Tropic.Step.sign_zero _ _ q62 (@Iff.mpr _ _ (Tropic.Step.pow_odd Mist.kit q8 q17 1 rfl true) q105) :); have q107 := (@Iff.mp
       (Tropic.Good Mist.kit false false q17) (Tropic.Good Mist.kit false false q8) (Tropic.Step.pow_zero_link Mist.kit q8 q17 2 rfl) q106 :); have q108 := (@Iff.mpr (Tropic.Good Mist.kit false false q9)
       (Tropic.Good Mist.kit false false q8) (Tropic.Step.pow_zero_link Mist.kit q8 q9 1 rfl) q107 :); have q109 := (Tropic.Step.prod_left Mist.kit q9 q10 q13 (@Eq.refl ℝ q13) q108 :); have q110 := (@Iff.mp
       (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q6) q57 (Tropic.Step.of_zero Mist.kit q13 true q109) :); (Mist.Rule.bridge_pn q6 r false q52 (Classical.byContradiction q56) q110 :)
     have q113 := Tropic.Lin.ofGood _ _ true q14 true _ _ q40 (Mist.Rule.bridge_lr q8 r false q54 q112)
     have q114 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 15))) q113 2
     have q115 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 13)) q104 _ q114
     have q124 := fun (q117 : Tropic.Good Mist.kit true true r) => have q118 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q8 q17 1 rfl true) (Mist.Rule.bridge_nn q8 r true q54 q117) :); have q119 := (@Iff.mp
       (Tropic.Good Mist.kit false false q17) (Tropic.Good Mist.kit false false q8) (Tropic.Step.pow_zero_link Mist.kit q8 q17 2 rfl) (Tropic.Step.sign_zero _ _ q62 q118) :); have q120 := (@Iff.mpr (Tropic.Good Mist.kit false false q9)
       (Tropic.Good Mist.kit false false q8) (Tropic.Step.pow_zero_link Mist.kit q8 q9 1 rfl) q119 :); have q121 := (Tropic.Step.prod_left Mist.kit q9 q10 q13 (@Eq.refl ℝ q13) q120 :); have q122 := (@Iff.mp
       (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q6) q57 (Tropic.Step.of_zero Mist.kit q13 true q121) :); (Mist.Rule.bridge_pn q6 r false q52 (Classical.byContradiction q56) q122 :)
     have q135 := fun (q69 : Tropic.Good Mist.kit false false q2) => have q72 := (Tropic.Step.of_zero Mist.kit (Real.log q2) false (Mist.Rule.log_z _ q69) :); have q73 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q71)
       (Tropic.Pack.spot (Nat.pow 95 2)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q44 q72) :); have q83 := (Tropic.Step.of_zero Mist.kit (Real.log q2) true (Mist.Rule.log_z _ q69) :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 95 2))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q44 q83) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q28 q74) :); have q85 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q14 _ q82) _ q84 :); have q126 := (fun (q75 : ¬Tropic.Good Mist.kit false false q76) => have q97 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q6 q2 q75) :);
       have q98 := (Tropic.Lin.ofGood _ _ true q14 true _ _ (Tropic.spot_intro Mist.kit q23 10 q12 95 rfl rfl) (Mist.Rule.bridge_lr q10 q2 false q97 q96) :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 95 10))) q98 _ q115 :); (Tropic.Lin.finish Mist.kit q23 true q14 true (Tropic.Pack.spot (Nat.pow 95 16)) (Tropic.spot_intro Mist.kit q23 16 q14 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 9)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 10)) (Tropic.Pack.spot (Nat.pow 95 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 8)) (Tropic.Pack.spot
       (Nat.pow 95 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 13)) (Tropic.Pack.spot
       (Nat.pow 95 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))))) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 15)) (Tropic.Pack.spot (Nat.pow 95 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 9)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 16)) (Tropic.Pack.spot (Nat.pow 95 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 2)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 13)) (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 95 15))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q116) 1 (@Tropic.checked _ q23 _ 95 rfl rfl) (Mist.Rule.bridge_s q6 r false q52 q124) :) :); have q127 := (Mist.Rule.bridge_eq _ _
       (Classical.byContradiction q126) :); have q128 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q11 (Real.log q6)) true q127 :); have q129 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
       (@Tropic.spot_intro _ q23 17 _ 95 rfl rfl) q128 :); have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q28 q74) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 95 17))) q129 :); have q133 := (fun (q131 : Tropic.Good Mist.kit true true q12) => Tropic.Lin.finish Mist.kit q23 true q14 true (Tropic.Pack.spot (Nat.pow 95 16)) (Tropic.spot_intro Mist.kit q23 16 q14 95 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 95 9)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 10)) (Tropic.Pack.spot (Nat.pow 95 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 11)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 8)) (Tropic.Pack.spot (Nat.pow 95 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 13)) (Tropic.Pack.spot (Nat.pow 95 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 14)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 95 7))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 15)) (Tropic.Pack.spot (Nat.pow 95 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 9)))) 2)
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 16)) (Tropic.Pack.spot (Nat.pow 95 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))))) 2)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 13))
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 15))) 2)))) (@Tropic.Lin.plus _ q23 _ q14 _ q85 _ (@Tropic.Lin.plus _ q23 _ q14 _ (@Tropic.Lin.ofGood _ q23 _ q14 _ q12 _
       (Tropic.spot_intro Mist.kit q23 10 q12 95 rfl rfl) q131) _ q115)) 1 (@Tropic.checked _ q23 _ 95 rfl rfl) (Mist.Rule.bridge_s q6 r false q52 q124) :);
       (Tropic.Lin.finish Mist.kit q23 true q12 true (Tropic.Pack.spot (Nat.pow 95 10)) (Tropic.spot_intro Mist.kit q23 10 q12 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 95 17)) (Tropic.Pack.spot (Nat.pow 95 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 10))
          (Tropic.Pack.spot (Nat.pow 95 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 11)))))) (Tropic.Pack.spot (Nat.pow 95 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 95 17))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q130) 0 (@Tropic.checked _ q23 _ 95 rfl rfl) q133 :)
     have q136 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q68 q135)
     have q137 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit r 2)) (Real.log q2)) q5) true q136
     have q138 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q47) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 4))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q34 q137)
     have q140 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q32) _ (@Tropic.Lin.rzPlus _ q23 _ q70 _ (@Tropic.Lin.radd _ q23 _ _ q30 q11 _ (Tropic.spot_intro Mist.kit q23 11 q11 95 rfl rfl) _ _
       (@Tropic.spot_intro _ q23 12 _ 95 rfl rfl) rfl))
     have q141 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q140 _ q81)
     have q142 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q28 q74) 2
     have q148 := fun (q139 : Tropic.Good Mist.kit false false q76) => have q143 := (Mist.Rule.bridge_lr q10 q6 false (Tropic.Step.of_zero Mist.kit q76 true q139) q96 :); have q144 := (Tropic.Lin.ofGood _ _ true q14 true _ _
       (@Tropic.spot_intro _ q23 17 _ 95 rfl rfl) q143 :); have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 17))) q144 _ q115 :); have q146 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q141 _ q142) _ q145 :); (Tropic.Lin.finish Mist.kit q23 true q14 true (Tropic.Pack.spot (Nat.pow 95 16)) (Tropic.spot_intro Mist.kit q23 16 q14 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                             (Tropic.Pack.spot (Nat.pow 95 9)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 17)) (Tropic.Pack.spot (Nat.pow 95 7)))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 8)) (Tropic.Pack.spot (Nat.pow 95 11))) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 95 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 13))
                                                             (Tropic.Pack.spot (Nat.pow 95 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 14)) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 95 7))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 15)) (Tropic.Pack.spot (Nat.pow 95 1)))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 9)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 16))
                                                             (Tropic.Pack.spot (Nat.pow 95 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))) 2))
                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 13)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 95 15))) 2)))) q146 1 (@Tropic.checked _ q23 _ 95 rfl rfl) (Mist.Rule.bridge_s q6 r false q52 q124) :)
     have q149 := Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q6 q2 q148)
     have q150 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro Mist.kit q23 10 q12 95 rfl rfl) (Tropic.Step.of_zero Mist.kit q12 true q149)
     have q151 := Tropic.Lin.ofGood _ _ true q7 true _ _ q40 (Mist.Rule.bridge_lr q8 r false q54 q112)
     have q152 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 15))) q151 2
     have q153 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 13)) (@Tropic.Lin.ofGood _ q23 _ q7 _ _ _ (@Tropic.spot_intro _ q23 13 _ 95 rfl rfl) q103) _ q152
     have q154 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 10))) q150 _ q153
     let q157 : ℝ := Tropic.Op.sub Mist.kit q15 q21
     have q159 := Tropic.spot_intro Mist.kit q23 19 (Real.log q3) 95 rfl rfl
     have q160 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q23 18 q16 95 rfl rfl) _ _ q159 _ _ (Mist.Rule.log_pow q3 2)
     have q161 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q23 _ (@Tropic.Lin.rscale _ q23 _ _ (@Tropic.spot_intro _ q23 20 _ 95 rfl rfl) _ _ q31 1 3 (@Mist.Rule.log_pow q8 3))) 2
     have q162 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q23 21 _ 95 rfl rfl) _ _ q159 _ _ (Tropic.spot_intro Mist.kit q23 22 q19 95 rfl rfl) (Tropic.Op.subRow Mist.kit q19 (Real.log q3))
     have q163 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ q23 _ _ (@Tropic.spot_intro _ q23 20 _ 95 rfl rfl) q19 _ (Tropic.spot_intro Mist.kit q23 22 q19 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 23 _ 95 rfl rfl) rfl) 2
     have q164 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q162 2) _ q163
     have q165 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q160 _ q161) _ q164
     have q166 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q23 _ (@Tropic.Lin.radd _ q23 _ _ (@Tropic.spot_intro _ q23 24 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 25 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 23 _ 95 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) 2
     have q167 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.req _ q23 _ _ (@Tropic.spot_intro _ q23 25 _ 95 rfl rfl) _ _ q28 (@Mist.Rule.eq_log q20 q6 (@rho_y E w qi1 S n))) 2
     have q168 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q166 _ q167) _ (@Tropic.Lin.rzPlus _ q23 _ (@Tropic.Lin.rzTimes _ q23 _ (Tropic.Lin.radd _ _ _ _ q40 _ _ q25 _ _ q31 q41) 6) _ (@Tropic.Lin.rzTimes _ q23 _
       (Tropic.Lin.rzNeg _ _ _ q79) 6))
     have q169 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q165 _ q168)
     have q170 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q28 q74) 4
     have q176 := Tropic.spot_intro Mist.kit q23 20 (Real.log q17) 95 rfl rfl
     have q177 := Tropic.Lin.rscale _ _ _ _ q176 _ _ q31 _ _ (Mist.Rule.log_pow q8 3)
     have q178 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q23 26 _ 95 rfl rfl) _ _ q28 _ _ (Tropic.spot_intro Mist.kit q23 22 q19 95 rfl rfl) (Tropic.Op.subRow Mist.kit q19 (Real.log q6))
     have q179 := Tropic.Lin.radd _ _ _ _ q176 _ _ (Tropic.spot_intro Mist.kit q23 22 q19 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 23 _ 95 rfl rfl) rfl
     have q180 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q177) _ (Tropic.Lin.rzPlus _ _ _ q178 _ q179)
     have q181 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q23 _ (@Tropic.Lin.radd _ q23 _ _ (@Tropic.spot_intro _ q23 24 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 25 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 23 _ 95 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.req _ q23 _ _ (@Tropic.spot_intro _ q23 25 _ 95 rfl rfl) _ _ q28 (@Mist.Rule.eq_log q20 q6 (@rho_y E w qi1 S n)))
     have q182 := Tropic.Lin.rzPlus _ _ _ q181 _ (@Tropic.Lin.rzPlus _ q23 _ (@Tropic.Lin.rzTimes _ q23 _ (Tropic.Lin.radd _ _ _ _ q40 _ _ q25 _ _ q31 q41) 3) _ (@Tropic.Lin.rzTimes _ q23 _ (Tropic.Lin.rzNeg _ _ _ q79) 3))
     have q183 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q180 _ q182)
     have q184 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q28 q74) 3
     have q186 := Mist.Rule.eq_sign q20 q6 true (@rho_y E _ qi1 _ n)
     have q189 := fun (q185 : Tropic.Good Mist.kit true true q18) => have q187 := (@Iff.mp (Tropic.Good Mist.kit true true q20) (Tropic.Good Mist.kit true true q6) q186 (Tropic.Step.prod_sign _ _ _ _ rfl _ _ q62 q185) :);
       (Mist.Rule.bridge_pn q6 r false q52 (Classical.byContradiction q56) q187 :)
     have q197 := fun (q192 : Tropic.Good Mist.kit false false q17) => have q193 := (@Iff.mpr (Tropic.Good Mist.kit false false q9) (Tropic.Good Mist.kit false false q8) (Tropic.Step.pow_zero_link Mist.kit q8 q9 1 rfl) (@Iff.mp _ _
       (Tropic.Step.pow_zero_link Mist.kit q8 q17 2 rfl) q192) :); have q194 := (Tropic.Step.prod_left Mist.kit q9 q10 q13 (@Eq.refl ℝ q13) q193 :); have q195 := (@Iff.mp (Tropic.Good Mist.kit true true q13)
       (Tropic.Good Mist.kit true true q6) q57 (Tropic.Step.of_zero Mist.kit q13 true q194) :); (Mist.Rule.bridge_pn q6 r false q52 (Classical.byContradiction q56) q195 :)
     have q202 := fun (q198 : Tropic.Good Mist.kit false false q18) => have q199 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ q62 (Tropic.Step.of_zero Mist.kit q18 true q198) :); have q200 := (@Iff.mp (Tropic.Good Mist.kit true true q20)
       (Tropic.Good Mist.kit true true q6) q186 q199 :); (Mist.Rule.bridge_pn q6 r false q52 (Classical.byContradiction q56) q200 :)
     have q203 := Tropic.Step.prod_nz Mist.kit q17 q18 q20 (@Eq.refl ℝ q20) q197 q202
     have q204 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q17) q19) (Real.log q20)) false (Mist.Rule.log_mul _ _ _ rfl q203)
     have q205 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro _ q23 24 _ 95 rfl rfl) q204
     have q206 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 15))) q113 3
     have q207 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 24)) q205 _ q206
     have q211 := fun (q175 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q18 q6)) => have q190 := (Mist.Rule.bridge_lr q18 q6 false (Tropic.Step.of_zero _ _ true q175) q189 :);
       have q191 := (Tropic.Lin.ofGood _ _ true q14 true _ _ (@Tropic.spot_intro _ q23 26 _ 95 rfl rfl) q190 :); have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 26))) q191 _ q207 :);
       have q209 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q183 _ q184) _ q208 :);
       (Tropic.Lin.finish Mist.kit q23 true q14 true (Tropic.Pack.spot (Nat.pow 95 16)) (Tropic.spot_intro Mist.kit q23 16 q14 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 9)) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 95 26)) (Tropic.Pack.spot (Nat.pow 95 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 20)) (Tropic.Pack.spot (Nat.pow 95 22)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 23)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 24)) (Tropic.Pack.spot (Nat.pow 95 25)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 23))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 15)) (Tropic.Pack.spot (Nat.pow 95 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 9)))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 95 16)) (Tropic.Pack.spot (Nat.pow 95 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))))) 3)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))) 3)) (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 26))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 24)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 15))) 3)))) q209 2 (@Tropic.checked _ q23 _ 95 rfl rfl)
          (Mist.Rule.bridge_s q6 r false q52 q124) :)
     have q212 := Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q6 q3 q211)
     have q213 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q19 (Real.log q3)) true q212
     have q214 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro _ q23 21 _ 95 rfl rfl) q213
     have q215 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 21))) q214 2
     have q216 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 24)) q205 2
     have q217 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 15))) q113 6
     have q218 := Tropic.Lin.plus _ _ _ _ _ q215 _ (Tropic.Lin.plus _ _ _ _ _ q216 _ q217)
     have q221 := fun (q158 : Tropic.Good Mist.kit true true q15) => have q171 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit q3 q15 1 rfl) q158 :); have q172 := (Tropic.Step.of_zero Mist.kit q16 true
       (Mist.Rule.log_z _ q171) :); have q173 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro Mist.kit q23 18 q16 95 rfl rfl) q172 :); have q174 := (Tropic.Lin.plus _ _ _ _ _ q170 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 95 18))) q173 :); have q219 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q169 _ q174) _ q218 :);
       (Tropic.Lin.finish Mist.kit q23 true q14 true (Tropic.Pack.spot (Nat.pow 95 16)) (Tropic.spot_intro Mist.kit q23 16 q14 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 19)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 95 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 9)) 3)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 21))
          (Tropic.Pack.spot (Nat.pow 95 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 22)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 20)) (Tropic.Pack.spot (Nat.pow 95 22)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 23)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 24)) (Tropic.Pack.spot
          (Nat.pow 95 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 23))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7)))) 2)) (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 15)) (Tropic.Pack.spot (Nat.pow 95 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 9)))) 6) (Tropic.Pack.times (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 16)) (Tropic.Pack.spot (Nat.pow 95 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))))) 6)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 95 7))) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 18))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 21))) 2) (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 95 24)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 15))) 6)))) q219 5 (@Tropic.checked _ q23 _ 95 rfl rfl) (Mist.Rule.bridge_s q6 r false q52 q124) :)
     have q223 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ q23 _ _ (@Tropic.spot_intro _ q23 27 _ 95 rfl rfl) _ _ q44 1 3 (@Mist.Rule.log_pow q2 3))
     have q224 := Tropic.spot_intro Mist.kit q23 27 (Real.log q21) 95 rfl rfl
     have q225 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q23 28 q22 95 rfl rfl) _ _ q224 _ _ (Tropic.spot_intro Mist.kit q23 18 q16 95 rfl rfl) (Tropic.Op.subRow Mist.kit q16 (Real.log q21))
     have q226 := Tropic.Lin.rzPlus _ _ _ q160 _ (Tropic.Lin.rzPlus _ _ _ q223 _ q225)
     have q227 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q23 _ (@Tropic.Lin.radd _ q23 _ _ q30 q11 _ (Tropic.spot_intro Mist.kit q23 11 q11 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 12 _ 95 rfl rfl) rfl)) 3
     have q228 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q23 _ (Tropic.Lin.rzNeg _ _ _ q45) 3) _ q227
     have q229 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q23 _ q32 3) _ q228
     have q230 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q23 _ (@Tropic.Lin.radd _ q23 _ _ (@Tropic.spot_intro _ q23 13 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 14 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 12 _ 95 rfl rfl)
       (@Tropic.Op.subRow _ _ _)) 3) _ (@Tropic.Lin.rzPlus _ q23 _ (@Tropic.Lin.rzTimes _ q23 _ (@Tropic.Lin.rzNeg _ q23 _ q39) 3) _ q161)
     have q231 := Tropic.Lin.rzPlus _ _ _ q230 _ (@Tropic.Lin.rzPlus _ q23 _ q164 _ (Tropic.Lin.rzPlus _ _ _ q166 _ q167))
     have q232 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q226 _ q229) _ q231
     have q234 := Tropic.Step.pow_even Mist.kit r (Tropic.Op.pow Mist.kit r 2) 1 rfl
     have q235 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Theta.x E.T S)
     have q236 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q4) false false q234 (And.left q235)
     have q239 := fun (q233 : Tropic.Good Mist.kit true true q2) => have q237 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q234 q233 :); (Tropic.Step.prod_nz _ _ _ _ rfl q68 q135 (Tropic.Step.sign_zero _ _ q236 q237) :)
     have q240 := Mist.Rule.bridge_l q10 q2 false (Tropic.Op.maxY Mist.kit q6 q2) q239
     have q241 := Tropic.Lin.ofGood _ _ true q22 false _ _ (Tropic.spot_intro Mist.kit q23 10 q12 95 rfl rfl) q240
     have q242 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 10)) q241 3
     have q243 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q28 q74) _ q242
     have q244 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q232) _ q243
     have q245 := Tropic.spot_intro Mist.kit q23 13 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q11) (Real.log q13)) 95 rfl rfl
     have q246 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q11) (Real.log q13)) true (Mist.Rule.log_mul _ _ _ rfl q102)
     have q247 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 13))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q245 q246) 3
     have q248 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 21))) (@Tropic.Lin.ofGood _ q23 _ q22 _ _ _ (@Tropic.spot_intro _ q23 21 _ 95 rfl rfl) q213) 2
     have q249 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 24)) (@Tropic.Lin.ofGood _ q23 _ q22 _ _ _ (@Tropic.spot_intro _ q23 24 _ 95 rfl rfl) q204) 2
     have q250 := Tropic.Lin.plus _ _ _ _ _ q247 _ (Tropic.Lin.plus _ _ _ _ _ q248 _ q249)
     have q252 := fun (q222 : ¬Tropic.Good Mist.kit true false q22) => Tropic.Lin.finish Mist.kit q23 true q22 false (Tropic.Pack.spot (Nat.pow 95 28)) (Tropic.spot_intro Mist.kit q23 28 q22 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 19)) 2))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 2)) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 95 28)) (Tropic.Pack.spot (Nat.pow 95 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 18)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 8)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 9)) 2))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 10)) (Tropic.Pack.spot
       (Nat.pow 95 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 11))))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 8)) (Tropic.Pack.spot (Nat.pow 95 11)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12))))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 13)) (Tropic.Pack.spot (Nat.pow 95 14)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12)))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))))) 3)
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 9)) 3)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 21)) (Tropic.Pack.spot (Nat.pow 95 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 22)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 20)) (Tropic.Pack.spot (Nat.pow 95 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 23)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 24)) (Tropic.Pack.spot (Nat.pow 95 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 23))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 25))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7)))) 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 10)) 3))) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 13))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 21))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 24)) 2))))
       (Tropic.Lin.plus _ _ _ _ _ q244 _ q250) 0 (@Tropic.checked _ q23 _ 95 rfl rfl) q222
     have q254 := fun (q156 : ¬Tropic.Good Mist.kit true false q157) => Mist.Rule.bridge_sr _ _ false q156 q221 (Classical.byContradiction q252)
     have q259 := fun (q256 : Tropic.Good Mist.kit true true q21) => have q257 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q234 (@Iff.mp _ _ (@Tropic.Step.pow_odd _ q2 q21 1 rfl _) q256) :);
       (Tropic.Step.prod_nz _ _ _ _ rfl q68 q135 (Tropic.Step.sign_zero _ _ q236 q257) :)
     have q261 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q23 _ q160) _ (@Tropic.Lin.rzPlus _ q23 _ (@Tropic.Lin.rscale _ q23 _ _ q224 _ _ q44 1 3 (@Mist.Rule.log_pow q2 3)) _ (@Tropic.Lin.rzNeg _ q23 _ q225))
     have q262 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q23 _ q45 3) _ (@Tropic.Lin.rzTimes _ q23 _ (@Tropic.Lin.radd _ q23 _ _ q30 q11 _ (Tropic.spot_intro Mist.kit q23 11 q11 95 rfl rfl) _ _
       (@Tropic.spot_intro _ q23 12 _ 95 rfl rfl) rfl) 3)
     have q263 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q23 _ (Tropic.Lin.rzNeg _ _ _ q32) 3) _ q262
     have q264 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q23 _ (@Tropic.Lin.radd _ q23 _ _ q245 _ _ (@Tropic.spot_intro _ q23 14 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 12 _ 95 rfl rfl) (@Tropic.Op.subRow _ _ _))) 3
     have q265 := Tropic.Lin.rzPlus _ _ _ q264 _ (@Tropic.Lin.rzPlus _ q23 _ (@Tropic.Lin.rzTimes _ q23 _ q39 3) _ (@Tropic.Lin.rzTimes _ q23 _ q177 2))
     have q266 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q23 _ (@Tropic.Lin.req _ q23 _ _ (@Tropic.spot_intro _ q23 25 _ 95 rfl rfl) _ _ q28 (@Mist.Rule.eq_log q20 q6 (@rho_y E _ qi1 _ n)))) 2
     have q267 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q23 _ (@Tropic.Lin.radd _ q23 _ _ (@Tropic.spot_intro _ q23 24 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 25 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q23 23 _ 95 rfl rfl)
       (@Tropic.Op.subRow _ _ _)) 2) _ q266
     have q268 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q23 _ (@Tropic.Lin.rzTimes _ q23 _ (@Tropic.Lin.rzNeg _ q23 _ q162) 2) _ (@Tropic.Lin.rzTimes _ q23 _ (@Tropic.Lin.rzNeg _ q23 _ q179) 2)) _ q267
     have q269 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q261 _ q263) _ (Tropic.Lin.rzPlus _ _ _ q265 _ q268)
     have q270 := Tropic.Step.of_zero Mist.kit (Real.log q6) false Real.log_one
     have q271 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro Mist.kit q23 10 q12 95 rfl rfl) (Tropic.Step.of_zero Mist.kit q12 true q149)
     have q272 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 10))) q271 3
     have q273 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 7)) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q28 q270) _ q272
     have q274 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q269) _ q273
     have q275 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 13)) (@Tropic.Lin.ofGood _ q23 _ q22 _ _ _ q245 q103) 3
     have q276 := Tropic.spot_intro Mist.kit q23 21 (Tropic.Op.sub Mist.kit q19 (Real.log q3)) 95 rfl rfl
     have q277 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q19 (Real.log q3)) false q212
     have q278 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 21)) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q276 q277) 2
     have q279 := Tropic.spot_intro Mist.kit q23 24 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q17) q19) (Real.log q20)) 95 rfl rfl
     have q280 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q17) q19) (Real.log q20)) true (Mist.Rule.log_mul _ _ _ rfl q203)
     have q281 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 24))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q279 q280) 2
     have q282 := Tropic.Lin.plus _ _ _ _ _ q275 _ (Tropic.Lin.plus _ _ _ _ _ q278 _ q281)
     have q284 := fun (q260 : ¬Tropic.Good Mist.kit true true q22) => Tropic.Lin.finish Mist.kit q23 true q22 true (Tropic.Pack.spot (Nat.pow 95 28)) (Tropic.spot_intro Mist.kit q23 28 q22 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 19)) 2))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 2)) 3))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 95 28)) (Tropic.Pack.spot (Nat.pow 95 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 18))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 95 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 9)) 2)))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 10))
       (Tropic.Pack.spot (Nat.pow 95 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 11)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 8)) (Tropic.Pack.spot (Nat.pow 95 11)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12)))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 13)) (Tropic.Pack.spot
       (Nat.pow 95 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12))))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7)))) 3)
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 9)) 3))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 21)) (Tropic.Pack.spot (Nat.pow 95 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 22))))) 2) (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 20)) (Tropic.Pack.spot (Nat.pow 95 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 23))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 24)) (Tropic.Pack.spot (Nat.pow 95 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 23)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 95 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7))))) 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 7)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 10))) 3))) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 13)) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 21)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 24))) 2))))
       (Tropic.Lin.plus _ _ _ _ _ q274 _ q282) 0 (@Tropic.checked _ q23 _ 95 rfl rfl) q260
     have q286 := fun (q255 : ¬Tropic.Good Mist.kit true true q157) => Mist.Rule.bridge_s _ _ false q255 q259 (Classical.byContradiction q284)
     have q287 := Tropic.Step.sign_zero _ _ (Classical.byContradiction q254) (Classical.byContradiction q286)
     have q288 := @Iff.mpr _ (Tropic.Good Mist.kit false false q157) (Tropic.Op.eqSub Mist.kit q15 q21) q287
     have q293 := fun (q291 : Tropic.Good Mist.kit true true q4) => Tropic.Step.prod_nz _ _ _ _ rfl q68 q135 (Tropic.Step.sign_zero _ _ q236 q291)
     have q295 := fun (q1 : (¬(1 ≤ r ^ 2 * q2 ∧ q3 ^ 2 = q2 ^ 3) :)) => have q290 := (fun (q155 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q4)) => have q289 := (@Iff.mpr (1 ≤ r ^ 2 * q2 :) (Tropic.Good Mist.kit true true
       (Tropic.Op.sub Mist.kit q6 q4)) (Tropic.Op.leSub Mist.kit q6 q4) q155 :); (q1 (And.intro q289 q288) :) :);
       (Tropic.Lin.finish Mist.kit q23 true q7 true (Tropic.Pack.spot (Nat.pow 95 6)) (@Tropic.spot_intro _ _ 6 _ 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 0))
          (Tropic.Pack.spot (Nat.pow 95 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 4)) (Tropic.Pack.spot (Nat.pow 95 5)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 6)) (Tropic.Pack.spot (Nat.pow 95 5))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 95 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 9)) 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 10)) (Tropic.Pack.spot (Nat.pow 95 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 8))
          (Tropic.Pack.spot (Nat.pow 95 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 13)) (Tropic.Pack.spot
          (Nat.pow 95 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7)))) (Tropic.Pack.times
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 15)) (Tropic.Pack.spot (Nat.pow 95 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 9)))) 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 4))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 13)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 15))) 2))))
          (Tropic.Lin.plus _ _ _ _ _ q138 _ q154) 0 (@Tropic.checked _ q23 _ 95 rfl rfl) (Mist.Rule.bridge_s q6 q4 false q290 q293) :)
     exact Classical.byContradiction q295)
  obtain ⟨x,y⟩ := bounds hp np
  obtain ⟨u,v⟩ := bounds hq nq
  obtain ⟨X,Y⟩ := bounds (by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1
                              let q2 := rho E w (P + Q)
                              have q3 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log r)
                              let q4 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log r)
                              let q5 := rho E w P
                              let q6 := rho E w Q
                              let q7 := Tropic.Op.sup Mist.kit q5 q6
                              have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              let q9 := World.loss w 2
                              let q10 := Tropic.Op.mul Mist.kit q9 q7
                              let q11 := Tropic.Step.one Mist.kit
                              let q12 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log r)
                                                                       (Tropic.fork Mist.kit 2 (fun h => Real.log q2) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log r))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                                       Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)) (Tropic.fork Mist.kit 6 (fun h => Real.log q7) fun h => Real.log q9))) (Tropic.fork Mist.kit 11
                                (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q7))
                                (Real.log q10)) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q10))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Real.log q11)
                                fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log r)) (Tropic.fork Mist.kit 14 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)))) }
                              have q13 := Tropic.spot_intro Mist.kit q12 1 (Real.log r) 27 rfl rfl
                              have q14 := Tropic.spot_intro Mist.kit q12 2 (Real.log q2) 27 rfl rfl
                              have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 0 q4 27 rfl rfl) _ _ q13 _ _ q14 q3
                              have q16 := Tropic.spot_intro Mist.kit q12 3 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log r)) 27 rfl rfl
                              have q17 := Tropic.spot_intro Mist.kit q12 4 (Real.log q5) 27 rfl rfl
                              have q18 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log r)
                              have q19 := Tropic.spot_intro Mist.kit q12 5 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)) 27 rfl rfl
                              have q20 := Tropic.spot_intro Mist.kit q12 6 (Real.log q7) 27 rfl rfl
                              have q21 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q5)
                              have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q13 _ _ q17 q18) _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q17 _ _ q20 q21)
                              have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q22
                              have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q12 _ _ (@Tropic.spot_intro _ q12 7 _ 27 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro _ q12 8 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q12 _
                                (@Tropic.Lin.radd _ q12 _ _ (@Tropic.spot_intro _ q12 9 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q12 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q12 8 _ 27 rfl rfl) (@Tropic.Op.subRow _ _ _)))
                              have q25 := Tropic.spot_intro Mist.kit q12 7 (Real.log q9) 27 rfl rfl
                              have q26 := Tropic.spot_intro Mist.kit q12 12 (Real.log q11) 27 rfl rfl
                              have q27 := Mist.Rule.eq_log _ q11 (@World.loss_ultra _ qi1 2)
                              have q28 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q25 _ _ q26 q27)
                              have q29 := Tropic.spot_intro Mist.kit q12 11 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q10)) 27 rfl rfl
                              have q30 := Tropic.spot_intro Mist.kit q12 10 (Real.log q10) 27 rfl rfl
                              have q31 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q10)
                              have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ q14 q31) _ q28
                              have q33 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q32)
                              have q39 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 r)) (Tropic.Op.leSub Mist.kit q6 r) hq
                              have q41 := fun (q38 : ¬Tropic.Good Mist.kit true false r) => Mist.Rule.bridge_np q6 r true q39 q38 (And.left (rho_basic E w Q))
                              have q42 := Mist.Rule.eq_sign _ q11 false (@World.loss_ultra _ qi1 2)
                              have q45 := fun (q43 : ¬Tropic.Good Mist.kit true false q11) => Mist.Rule.bridge_np q6 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q11) (@And.left _ _ (@And.right _ _ (rho_basic E w Q)))) q43 (And.left
                                (rho_basic E w Q))
                              have q46 := @Iff.mpr (Tropic.Good Mist.kit true false q9) (Tropic.Good Mist.kit true false q11) q42 (Classical.byContradiction q45)
                              have q48 := Tropic.spot_intro Mist.kit q12 13 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log r)) 27 rfl rfl
                              have q49 := Tropic.spot_intro Mist.kit q12 14 (Real.log q6) 27 rfl rfl
                              have q50 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log r)
                              have q51 := Tropic.spot_intro Mist.kit q12 15 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)) 27 rfl rfl
                              have q52 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q6)
                              have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q48 _ _ q13 _ _ q49 q50) _ (Tropic.Lin.radd _ _ _ _ q51 _ _ q49 _ _ q20 q52)
                              have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q53
                              have q55 := Tropic.Lin.rzPlus _ _ _ q54 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q32)
                              have q63 := Tropic.Step.of_zero Mist.kit (Real.log q11) true Real.log_one
                              have q67 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q11)) (Tropic.Op.leSub Mist.kit q2 q11) (@And.left _ _ (@And.right _ _ (@rho_basic E w _)))
                              have q68 := Mist.Rule.eq_sign _ q11 true (@World.loss_ultra _ qi1 2)
                              have q99 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 r)) (Tropic.Op.leSub Mist.kit q5 r) hp
                              have q113 := fun (q1 : ¬q2 ≤ r) => have q37 := (fun (q35 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 r)) => have q36 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 r))
                                (Tropic.Op.leSub Mist.kit q2 r) q35 :); (q1 q36 :) :); have q71 := (fun (q66 : Tropic.Good Mist.kit false false q9) => have q69 := (@Iff.mp (Tropic.Good Mist.kit true true q9)
                                (Tropic.Good Mist.kit true true q11) q68 (Tropic.Step.of_zero Mist.kit q9 true q66) :); (Mist.Rule.bridge_pn q2 r false q37 (Classical.byContradiction q41) (Mist.Rule.bridge_nn q2 q11 true q67 q69) :) :);
                                have q76 := (fun (q72 : Tropic.Good Mist.kit false false q7) => have q73 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ q46 (Tropic.Step.of_zero _ _ true q72) :); have q74 := (Mist.Rule.bridge_nn q2 q10 true
                                (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q10) (@And.left _ _ (@rho_add_rules E w P Q))) q73 :); (Mist.Rule.bridge_pn q2 r false q37 (Classical.byContradiction q41) q74 :) :);
                                have q77 := (Tropic.Step.prod_nz Mist.kit q9 q7 q10 (@Eq.refl ℝ q10) q71 q76 :); have q78 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q7))
                                (Real.log q10)) false (Mist.Rule.log_mul _ _ _ rfl q77) :); have q79 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro _ q12 9 _ 27 rfl rfl) q78 :); have q80 := (Mist.Rule.bridge_pn q2 r false q37
                                (Classical.byContradiction q41) :); have q81 := (Mist.Rule.bridge_lr q2 q10 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q10) (@And.left _ _ (@rho_add_rules E w P Q))) q80 :);
                                have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ true q4 true _ _ q29 q81) :); have q93 := (fun
                                (q47 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q7 q5)) => have q57 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q5 q6 q47) :); have q61 := (fun
                                (q56 : Tropic.Good Mist.kit true true q6) => have q58 := (Tropic.Step.prod_sign _ _ q7 q10 rfl _ true q46 (Mist.Rule.bridge_nn q7 q6 true q57 q56) :); have q59 := (Mist.Rule.bridge_nn q2 q10 true (@Iff.mp _ _
                                (@Tropic.Op.leSub _ q2 q10) (@And.left _ _ (@rho_add_rules E w P Q))) q58 :); (Mist.Rule.bridge_pn q2 r false q37 (Classical.byContradiction q41) q59 :) :);
                                have q62 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q48 (Mist.Rule.bridge_lr q6 r false q39 q61) :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) q62
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q26 q63) :); have q65 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q55) _ q64 :);
                                have q83 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q5 q6 q47) :); have q84 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)) true q83 :);
                                have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q51 q84) _ q82 :); have q91 := (fun (q86 : Tropic.Good Mist.kit true true r) =>
                                have q87 := (Mist.Rule.bridge_nn q7 q6 true q57 (Mist.Rule.bridge_nn q6 r true q39 q86) :); have q88 := (Tropic.Step.prod_sign _ _ q7 q10 rfl _ true q46 q87 :); have q89 := (Mist.Rule.bridge_nn q2 q10 true
                                (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q10) (@And.left _ _ (@rho_add_rules E w P Q))) q88 :); (Mist.Rule.bridge_pn q2 r false q37 (Classical.byContradiction q41) q89 :) :);
                                (Tropic.Lin.finish Mist.kit q12 true q4 true (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.spot_intro Mist.kit q12 0 q4 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                                (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 27 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 27 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q85) 0 (@Tropic.checked _ q12 _ 27 rfl rfl)
                                (Mist.Rule.bridge_s q2 r false q37 q91) :) :); have q94 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q93) :); have q98 := (fun (q34 : Tropic.Good Mist.kit true true q5) =>
                                have q95 := (Tropic.Step.prod_sign _ _ q7 q10 rfl _ true q46 (Mist.Rule.bridge_nn q7 q5 true q94 q34) :); have q96 := (Mist.Rule.bridge_nn q2 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q10) (@And.left _ _
                                (@rho_add_rules E w P Q))) q95 :); (Mist.Rule.bridge_pn q2 r false q37 (Classical.byContradiction q41) q96 :) :); have q100 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q16
                                (Mist.Rule.bridge_lr q5 r false q99 q98) :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))
                                (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q26 q63) :); have q102 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q33) _ q101 :); have q103 := (Mist.Rule.bridge_eq _ _
                                (Classical.byContradiction q93) :); have q104 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)) true q103 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q19 q104) _ q82 :); have q111 := (fun (q106 : Tropic.Good Mist.kit true true r) => have q107 := (Mist.Rule.bridge_nn q7 q5 true q94
                                (Mist.Rule.bridge_nn q5 r true q99 q106) :); have q108 := (Tropic.Step.prod_sign _ _ q7 q10 rfl _ true q46 q107 :); have q109 := (Mist.Rule.bridge_nn q2 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q10)
                                (@And.left _ _ (@rho_add_rules E w P Q))) q108 :); (Mist.Rule.bridge_pn q2 r false q37 (Classical.byContradiction q41) q109 :) :);
                                (Tropic.Lin.finish Mist.kit q12 true q4 true (Tropic.Pack.spot (Nat.pow 27 0)) (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9))
                                   (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot
                                   (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))))))
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q105) 0 (@Tropic.checked _ q12 _ 27 rfl rfl)
                                   (Mist.Rule.bridge_s q2 r false q37 q111) :)
                              exact Classical.byContradiction q113)) ne
  exact param_bound (E.chord np nq ne) (E.on np) _ _ hr0 hr x u X y v Y

lemma param_nsmul {P} (hp : E.rho w P < 1) (n : ℕ) :
    w.v (n * E.param P - E.param (n • P)) ≤ E.rho w P ^ 5 := by
  induction n with
  | zero => simpa using pow_nonneg (E.rho_nonneg w P) 5
  | succ n ih =>
    have b := E.param_add w (E.rho_nsmul_le w n P) le_rfl hp
    rw [Nat.cast_succ,succ_nsmul]
    rw [show (n+1)*E.param P - E.param (n • P+P) =
      (n * E.param P - E.param (n • P)) +
        (E.param (n • P) + E.param P - E.param (n • P+P)) by ring]
    exact (Mist.Ultra.na _ _).trans (max_le ih b)

lemma rho_exact {P} (n : ℕ) (h : E.rho w P ^ 4 < w.v (n:ℂ)) :
    E.rho w (n • P) = w.v (n:ℂ) * E.rho w P := by
  have hp : E.rho w P < 1 := by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1
                                 let q2 := rho E w P
                                 let q3 := Tropic.Step.one Mist.kit
                                 have q4 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q2)
                                 let q5 := Tropic.Op.pow Mist.kit q2 4
                                 let q6 := Real.log q5
                                 let q7 := DFunLike.coe (World.v w) (Nat.cast n)
                                 let q8 := Real.log q7
                                 let q9 := Tropic.Op.sub Mist.kit q8 q6
                                 let q10 : (Tropic.Basis Mist.kit) := { base := 33, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q2)) (Tropic.fork Mist.kit 1 (fun h =>
                                                                          Real.log q2) fun h => Real.log q3)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q6) fun h => q9) (Tropic.fork Mist.kit 5 (fun h => q8) fun h =>
                                   Tropic.Op.sub Mist.kit q8 (Real.log q3))) }
                                 have q11 := Tropic.spot_intro Mist.kit q10 0 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q2)) 33 rfl rfl
                                 have q12 := Tropic.spot_intro Mist.kit q10 1 (Real.log q2) 33 rfl rfl
                                 have q13 := Tropic.spot_intro Mist.kit q10 2 (Real.log q3) 33 rfl rfl
                                 have q14 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q4) 4
                                 have q15 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q10 3 q6 33 rfl rfl) _ _ q12 _ _ (Mist.Rule.log_pow q2 4)
                                 have q16 := Tropic.Lin.radd Mist.kit q10 q9 (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro Mist.kit q10 4 q9 33 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 33 3))
                                   (Tropic.spot_intro Mist.kit q10 3 q6 33 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro Mist.kit q10 5 q8 33 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q6)
                                 have q17 := Tropic.Lin.rzNeg Mist.kit q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) q16
                                 have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 6 _ 33 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro Mist.kit q10 5 q8 33 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q3))
                                 have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
                                 have q20 := Tropic.Step.of_zero Mist.kit (Real.log q3) false Real.log_one
                                 have q21 := Tropic.Lin.times Mist.kit q10 true q9 (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q13 q20) 3
                                 have q22 := Tropic.Lin.plus Mist.kit q10 true q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot
                                   (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                   (Nat.pow 33 1)) 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))))
                                   (Tropic.Lin.ofZero _ _ true q9 _ q19) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 3) q21
                                 have q30 := fun (q28 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q5)) => Iff.mp (Tropic.Op.ltNot Mist.kit q5 q7) h (@Iff.mpr _ _ (@Tropic.Op.leSub _ q7 q5) q28)
                                 have q33 := fun (q27 : Tropic.Good Mist.kit true true q3) => have q31 := (Mist.Rule.bridge_nn q7 q3 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 q3) (@Mist.Ultra.nat _ _ _ qi1 n)) q27 :);
                                   (Mist.Rule.bridge_pn q7 q5 false q30 (Tropic.Step.pow_even Mist.kit q2 q5 2 rfl) q31 :)
                                 have q36 := Mist.Rule.bridge_pn q7 q5 false q30 (Tropic.Step.pow_even Mist.kit q2 q5 2 rfl)
                                 have q37 := Mist.Rule.bridge_lr q7 q3 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 q3) (@Mist.Ultra.nat _ _ _ qi1 n)) q36
                                 have q38 := Tropic.spot_intro Mist.kit q10 6 (Tropic.Op.sub Mist.kit q8 (Real.log q3)) 33 rfl rfl
                                 have q46 := fun (q1 : ¬q2 < 1) => have q25 := (fun (q23 : ¬Tropic.Op.le Mist.kit q3 q2) => have q24 := (@Iff.mpr (q2 < 1) _ (Tropic.Op.ltNot Mist.kit q2 q3) q23 :); (q1 q24 :) :); have q26 := (@Iff.mp _
                                   (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q2)) (Tropic.Op.leSub Mist.kit q3 q2) (Classical.byContradiction q25) :); have q34 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q11
                                   (Mist.Rule.bridge_lr q3 q2 false q26 q33) :); have q35 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) q34 4 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ q35
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q38 q37) :); have q44 := (fun (q40 : Tropic.Good Mist.kit true true q5) =>
                                   have q41 := (Tropic.Step.of_zero Mist.kit q2 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link _ q2 q5 3 rfl) (@Tropic.Step.sign_zero _ q5 (Tropic.Step.pow_even Mist.kit q2 q5 2 rfl) q40)) :);
                                   have q42 := (Mist.Rule.bridge_nn q7 q3 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 q3) (@Mist.Ultra.nat _ _ _ qi1 n)) (Mist.Rule.bridge_nn q3 q2 true q26 q41) :); (Mist.Rule.bridge_pn q7 q5 false q30
                                   (Tropic.Step.pow_even Mist.kit q2 q5 2 rfl) q42 :) :); (Tropic.Lin.finish Mist.kit q10 true q9 true (Tropic.Pack.spot (Nat.pow 33 4)) (@Tropic.spot_intro _ _ 4 _ 33 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
                                                                                             (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 33 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 33 5)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 3)) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q22 _ q39) 0 (@Tropic.checked _ q10 _ 33 rfl rfl) (Mist.Rule.bridge_s q7 q5 false q30 q44) :)
                                 exact Classical.byContradiction q46)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := rho E w (n • P)
   let q3 := DFunLike.coe (World.v w) (Nat.cast n)
   let q4 := rho E w P
   let q5 := Real.log q3
   let q6 := Tropic.Op.mul Mist.kit q3 q4
   let q7 := Real.log q6
   let q8 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q4)) q7
   let q9 := Tropic.Op.sub Mist.kit (Real.log q2) q7
   let q10 := DFunLike.coe (World.v w) (param E P)
   let q11 := param E (n • P)
   let q12 := DFunLike.coe (World.v w) q11
   let q13 := Nat.cast n * param E P
   let q14 := DFunLike.coe (World.v w) q13
   let q15 := Tropic.Op.mul Mist.kit q3 q10
   let q16 := Tropic.Op.pow Mist.kit q4 5
   let q17 := DFunLike.coe (World.v w) (q13 - q11)
   let q18 := Tropic.Op.pow Mist.kit q4 4
   let q19 := Tropic.Op.sub Mist.kit q5 (Real.log q18)
   let q20 : (Tropic.Basis Mist.kit) := { base := 37, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h =>
                                            Tropic.Op.add Mist.kit q5 (Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => q8) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q9) fun h => Real.log q2)
                                            (Tropic.fork Mist.kit 7 (fun h => Real.log q10) (Tropic.fork Mist.kit 8 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q12))))) (Tropic.fork Mist.kit 14
     (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q14) fun h => Tropic.Op.add Mist.kit q5 (Real.log q10)) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q10))
     (Real.log q15)) (Tropic.fork Mist.kit 13 (fun h => Real.log q15) fun h => Real.log q16))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q16)) (Tropic.fork Mist.kit 16
     (fun h => Real.log q17) fun h => Real.log q18)) (Tropic.fork Mist.kit 18 (fun h => q19) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q17)) fun h => Tropic.Op.sub Mist.kit (Real.log q17)
     (Real.log q14))))) }
   have q21 := Tropic.spot_intro Mist.kit q20 1 (Real.log q4) 37 rfl rfl
   have q22 := Tropic.spot_intro Mist.kit q20 2 (Tropic.Op.add Mist.kit q5 (Real.log q4)) 37 rfl rfl
   have q23 := @Eq.refl ℝ (Tropic.Op.add Mist.kit q5 (Real.log q4))
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q20 0 q5 37 rfl rfl) _ _ q21 _ _ q22 q23
   have q25 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q4)) q7
   have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q20 3 q8 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q20 4 q7 37 rfl rfl) _ _ q22 q25
   have q27 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzNeg _ _ _ q26)
   have q28 := Tropic.spot_intro Mist.kit q20 6 (Real.log q2) 37 rfl rfl
   have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q20 5 q9 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q20 4 q7 37 rfl rfl) _ _ q28 (Tropic.Op.subRow Mist.kit (Real.log q2) q7)
   have q30 := Tropic.spot_intro Mist.kit q20 7 (Real.log q10) 37 rfl rfl
   have q31 := Tropic.Lin.req _ _ _ _ q30 _ _ q21 (Mist.Rule.eq_log _ _ (@v_param _ _ qi1 _ hp))
   have q32 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
   have q33 := @v_param _ _ qi1 _ (LE.le.trans_lt (@rho_nsmul_le E _ qi1 n P) hp)
   have q34 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q20 8 _ 37 rfl rfl) _ _ q28 (Mist.Rule.eq_log _ _ q33)
   have q35 := Tropic.spot_intro Mist.kit q20 9 (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q12)) 37 rfl rfl
   have q36 := Tropic.spot_intro Mist.kit q20 8 (Real.log q12) 37 rfl rfl
   have q37 := Tropic.spot_intro Mist.kit q20 10 (Real.log q14) 37 rfl rfl
   have q38 := Tropic.Op.subRow Mist.kit (Real.log q14) (Real.log q12)
   have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q34) _ (Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q37 q38)
   have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q20 _ _ (@Tropic.spot_intro _ q20 12 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ q20 13 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ q20 11 _ 37 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
     (@Tropic.Lin.req _ q20 _ _ q37 _ _ (@Tropic.spot_intro _ q20 13 _ 37 rfl rfl) (@Mist.Rule.eq_log q14 q15 (@Mist.Abs.mul _ _ _ _ _)))
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q20 _ (@Tropic.Lin.radd _ q20 q5 _ (Tropic.spot_intro Mist.kit q20 0 q5 37 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro _ q20 11 _ 37 rfl rfl) rfl)) _ q40
   have q42 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q41)
   let q45 := Tropic.Op.sub Mist.kit q3 q18
   have q47 := fun (q44 : Tropic.Good Mist.kit true true q45) => Iff.mp (Tropic.Op.ltNot Mist.kit q18 q3) h (@Iff.mpr _ _ (@Tropic.Op.leSub _ q3 q18) q44)
   have q49 := fun (q43 : Tropic.Good Mist.kit false false q3) => Mist.Rule.bridge_pn q3 q18 false q47 (Tropic.Step.pow_even Mist.kit q4 q18 2 rfl) (Tropic.Step.of_zero Mist.kit q3 true q43)
   let q52 := Tropic.Op.sub Mist.kit q2 q6
   have q54 := Tropic.spot_intro Mist.kit q20 14 (Real.log q16) 37 rfl rfl
   have q55 := Tropic.Lin.rscale _ _ _ _ q54 _ _ q21 _ _ (Mist.Rule.log_pow q4 5)
   have q56 := Tropic.spot_intro Mist.kit q20 15 (Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q16)) 37 rfl rfl
   have q57 := Tropic.spot_intro Mist.kit q20 16 (Real.log q17) 37 rfl rfl
   have q58 := Tropic.Op.subRow Mist.kit (Real.log q17) (Real.log q16)
   have q59 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q55) _ (Tropic.Lin.radd _ _ _ _ q56 _ _ q54 _ _ q57 q58)
   have q60 := Tropic.spot_intro Mist.kit q20 17 (Real.log q18) 37 rfl rfl
   have q61 := Tropic.Lin.rscale _ _ _ _ q60 _ _ q21 _ _ (Mist.Rule.log_pow q4 4)
   have q62 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q20 18 q19 37 rfl rfl) _ _ q60 _ _ (Tropic.spot_intro Mist.kit q20 0 q5 37 rfl rfl) (Tropic.Op.subRow Mist.kit q5 (Real.log q18))
   have q63 := Tropic.spot_intro Mist.kit q20 19 (Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q17)) 37 rfl rfl
   have q64 := Tropic.Op.subRow Mist.kit (Real.log q12) (Real.log q17)
   have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q62) _ (Tropic.Lin.radd _ _ _ _ q63 _ _ q57 _ _ q36 q64)
   have q66 := Tropic.Lin.rzPlus _ _ _ q59 _ (Tropic.Lin.rzPlus _ _ _ q61 _ q65)
   have q67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q20 _ (@Tropic.Lin.rzPlus _ q20 _ (@Tropic.Lin.rzNeg _ q20 _ q24) _ q26) _ (@Tropic.Lin.rzPlus _ q20 _ (@Tropic.Lin.rzNeg _ q20 _ q29) _ q34)) _ q66
   have q69 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Nat.cast n)
   have q70 := Mist.Rule.eq_sign _ _ false (@v_param _ _ qi1 _ hp)
   have q71 := @Iff.mp (Tropic.Good Mist.kit true false q10) (Tropic.Good Mist.kit true false q4) q70 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q72 := Tropic.Step.prod_sign Mist.kit q3 q4 q6 (@Eq.refl ℝ q6) false false (And.left q69) q71
   have q73 := Mist.Rule.eq_sign _ (Tropic.Step.one Mist.kit) false (@World.loss_ultra _ qi1 (Nat.cast n))
   have q75 := Tropic.Op.leSub Mist.kit q4 (Tropic.Step.one Mist.kit)
   have q76 := @Iff.mp (q4 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 (Tropic.Step.one Mist.kit))) q75 (@And.left _ _ (@And.right _ _ (@rho_basic E w P)))
   have q78 := fun (q74 : ¬Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => Mist.Rule.bridge_np q4 (Tropic.Step.one Mist.kit) true q76 q74 q71
   have q79 := @Iff.mpr (Tropic.Good Mist.kit true false (World.loss w (Nat.cast n))) (Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) q73 (Classical.byContradiction q78)
   let q82 := Tropic.Op.mul Mist.kit (World.loss w (Nat.cast n)) q4
   have q83 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q82)) (Tropic.Op.leSub Mist.kit q2 q82) (rho_nsmul E w n P)
   have q92 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q20 _ _ q37 _ _ (@Tropic.spot_intro _ q20 13 _ 37 rfl rfl) (@Mist.Rule.eq_log q14 q15 (@Mist.Abs.mul _ _ _ _ _)))
   have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q20 _ (@Tropic.Lin.radd _ q20 _ _ (@Tropic.spot_intro _ q20 12 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ q20 13 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ q20 11 _ 37 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q92
   have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q20 q5 _ (Tropic.spot_intro Mist.kit q20 0 q5 37 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro _ q20 11 _ 37 rfl rfl) rfl) _ q93
   have q95 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q20 _ q34 _ (@Tropic.Lin.rzNeg _ q20 _ (Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q37 q38))) _ q94
   have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q20 _ (@Tropic.Lin.rzPlus _ q20 _ (@Tropic.Lin.rzNeg _ q20 _ q24) _ q26) _ (@Tropic.Lin.rzPlus _ q20 _ (@Tropic.Lin.rzNeg _ q20 _ q29) _ (@Tropic.Lin.rzNeg _ q20 _ q31))) _ q95
   let q99 := Tropic.Op.sub Mist.kit q14 q12
   have q106 := Mist.Rule.eq_sign _ _ true (@v_param _ _ qi1 _ hp)
   have q126 := fun (q124 : ¬Tropic.Good Mist.kit true false q45) => Iff.mp (Tropic.Op.ltNot Mist.kit q18 q3) h (@Iff.mpr _ _ (@Tropic.Op.leSub _ q3 q18) (@Tropic.Step.sign_cover _ q45 q124))
   have q138 := fun (q53 : ¬Tropic.Good Mist.kit true true q52) => have q85 := (fun (q68 : Tropic.Good Mist.kit false false q4) => have q80 := (@Iff.mpr (Tropic.Good Mist.kit false false q16) (Tropic.Good Mist.kit false false q4)
     (Tropic.Step.pow_zero_link Mist.kit q4 q16 4 rfl) q68 :); have q81 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q4 q16 2 rfl true) (Tropic.Step.of_zero _ _ true q80) :); have q84 := (Mist.Rule.bridge_nn q2 q82 true q83
     (Tropic.Step.prod_sign _ _ _ q82 rfl _ _ q79 q81) :); (Mist.Rule.bridge_pn q2 q6 false q53 q72 q84 :) :); have q86 := (Tropic.Step.prod_nz Mist.kit q3 q4 q6 rfl q49 q85 :); have q87 := (Tropic.Step.of_zero Mist.kit q8 true
     (Mist.Rule.log_mul _ _ _ rfl q86) :); have q88 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q20 3 q8 37 rfl rfl) q87 :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q67) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 3))) q88 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q96) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))) q88 :); have q103 := (fun
     (q101 : Tropic.Good Mist.kit true true q12) => Mist.Rule.bridge_pn q2 q6 false q53 q72 (@Iff.mp _ _ (Mist.Rule.eq_sign _ _ true q33) q101) :); have q110 := (fun (q105 : Tropic.Good Mist.kit false false q10) => have q107 := (@Iff.mp
     (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true q4) q106 (Tropic.Step.of_zero Mist.kit q10 true q105) :); have q108 := (Tropic.Step.prod_sign _ _ _ q82 (@Eq.refl ℝ q82) _ _ q79 q107 :);
     (Mist.Rule.bridge_pn q2 q6 false q53 q72 (Mist.Rule.bridge_nn q2 q82 true q83 q108) :) :); have q111 := (Tropic.Step.prod_nz Mist.kit q3 q10 q15 rfl q49 q110 :); have q112 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit q5 (Real.log q10)) (Real.log q15)) false (Mist.Rule.log_mul _ _ _ rfl q111) :); have q113 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro _ q20 12 _ 37 rfl rfl) q112 :); have q117 := (fun
     (q115 : Tropic.Good Mist.kit true true q6) => Tropic.Step.prod_nz Mist.kit q3 q4 q6 (@Eq.refl ℝ q6) q49 q85 (Tropic.Step.sign_zero _ _ q72 q115) :); have q119 := (fun (q91 : ¬DFunLike.coe (World.v w) q11 ≤ DFunLike.coe (World.v w)
     (q13 - q11)) => have q98 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ q13 q11 qi1))) q91 :); have q100 := (@Iff.mp _ (Tropic.Good Mist.kit false false q99) (Tropic.Op.eqSub Mist.kit q14 q12) q98 :);
     have q104 := (Mist.Rule.bridge_l q14 q12 false (Tropic.Step.of_zero _ _ false q100) q103 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Lin.ofGood _ _ true q9 false _ _ q35 q104) (Tropic.Pack.spot
     (Nat.pow 37 12)) q113 :); (Tropic.Lin.finish Mist.kit q20 true q9 true (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.spot_intro Mist.kit q20 5 q9 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5))
     (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot
     (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9))
     (Tropic.Pack.spot (Nat.pow 37 12)))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q114) 0 (@Tropic.checked _ q20 _ 37 rfl rfl) (Mist.Rule.bridge_s q2 q6 false q53 q117) :) :); have q120 := (@Iff.mp _ (Tropic.Good Mist.kit true true
     (Tropic.Op.sub Mist.kit q12 q17)) (Tropic.Op.leSub Mist.kit q12 q17) (Classical.byContradiction q119) :); have q122 := (fun (q90 : Tropic.Good Mist.kit true true q17) => have q121 := (@Iff.mp (Tropic.Good Mist.kit true true q12)
     (Tropic.Good Mist.kit true true q2) (Mist.Rule.eq_sign _ _ true q33) (Mist.Rule.bridge_nn q12 q17 true q120 q90) :); (Mist.Rule.bridge_pn q2 q6 false q53 q72 q121 :) :); have q123 := (Mist.Rule.bridge_lr q17 q16 false (@Iff.mp _ _
     (@Tropic.Op.leSub _ q17 q16) (@param_nsmul E w qi1 P hp n)) q122 :); have q131 := (fun (q127 : Tropic.Good Mist.kit true true q18) => have q128 := (Tropic.Step.of_zero _ _ true (@Iff.mpr _ _
     (Tropic.Step.pow_zero_link Mist.kit q4 q16 4 rfl) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link _ q4 q18 3 rfl) (@Tropic.Step.sign_zero _ q18 (Tropic.Step.pow_even Mist.kit q4 q18 2 rfl) q127))) :); have q129 := (Iff.mp
     (Tropic.Step.pow_odd Mist.kit q4 q16 2 rfl true) q128 :); have q130 := (Mist.Rule.bridge_nn q2 q82 true q83 (Tropic.Step.prod_sign _ _ _ q82 rfl _ _ q79 q129) :); (Mist.Rule.bridge_pn q2 q6 false q53 q72 q130 :) :);
     have q132 := (Mist.Rule.bridge_l q3 q18 false (Classical.byContradiction q126) q131 :); have q133 := (Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro Mist.kit q20 18 q19 37 rfl rfl) q132 :);
     have q134 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q63 (Mist.Rule.bridge_lr q12 q17 false q120 q103) :); have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 18)) q133 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 19))) q134 :); have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q56 q123) _ q135 :);
     (Tropic.Lin.finish Mist.kit q20 true q9 true (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.spot_intro Mist.kit q20 5 q9 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3))
        (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot (Nat.pow 37 4)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15))
        (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 37 1)) 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 37 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 37 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))))))
        (Tropic.Lin.plus _ _ _ _ _ q89 _ q136) 0 (@Tropic.checked _ q20 _ 37 rfl rfl) (Mist.Rule.bridge_s q2 q6 false q53 q117) :)
   have q152 := Tropic.spot_intro Mist.kit q20 20 (Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q14)) 37 rfl rfl
   have q153 := Tropic.Op.subRow Mist.kit (Real.log q17) (Real.log q14)
   have q154 := Tropic.Lin.radd _ _ _ _ q152 _ _ q37 _ _ q57 q153
   have q155 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q62) _ (Tropic.Lin.rzNeg _ _ _ q154)
   have q156 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q20 _ (@Tropic.Lin.rzPlus _ q20 _ q31 _ (Tropic.Lin.rzNeg _ _ _ q55)) _ (@Tropic.Lin.rzPlus _ q20 _ (Tropic.Lin.radd _ _ _ _ q56 _ _ q54 _ _ q57 q58) _ q61)) _
     (Tropic.Lin.rzPlus _ _ _ q155 _ q41)
   have q165 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (Nat.cast n) (param E P)
   have q166 := @Iff.mp (Tropic.Good Mist.kit true false q14) (Tropic.Good Mist.kit true false q15) (Mist.Rule.eq_sign _ _ false q165) (@And.left _ _ (@Mist.Abs.basic _ _ _ q13))
   have q173 := Tropic.spot_intro Mist.kit q20 12 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q10)) (Real.log q15)) 37 rfl rfl
   have q194 := fun (q1 : ¬q2 = q3 * q4) => have q141 := (fun (q51 : Tropic.Good Mist.kit true false q52) => have q139 := (Tropic.Step.sign_zero _ _ q51 (Classical.byContradiction q138) :); have q140 := (@Iff.mpr _
     (Tropic.Good Mist.kit false false q52) (Tropic.Op.eqSub Mist.kit q2 q6) q139 :); (q1 q140 :) :); have q146 := (fun (q50 : Tropic.Good Mist.kit false false q4) => have q142 := (Tropic.Step.of_zero _ _ true (@Iff.mpr _ _
     (Tropic.Step.pow_zero_link Mist.kit q4 q16 4 rfl) q50) :); have q143 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q4 q16 2 rfl true) q142 :); have q144 := (Tropic.Step.prod_sign Mist.kit q3 q4 q6 (@Eq.refl ℝ q6) false true
     (And.left q69) q143 :); (Mist.Rule.bridge_pn q2 q6 true q141 q144 (@Iff.mp _ _ (@Mist.Rule.eq_sign q12 q2 _ q33) (@And.left _ _ (@Mist.Abs.basic _ _ _ q11))) :) :); have q147 := (Tropic.Step.prod_nz Mist.kit q3 q4 q6 rfl q49 q146 :);
     have q148 := (Tropic.Step.of_zero Mist.kit q8 false (Mist.Rule.log_mul _ _ _ rfl q147) :); have q149 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q20 3 q8 37 rfl rfl) q148 :); have q150 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q9 _ q42) (Tropic.Pack.spot (Nat.pow 37 3)) q149 :); have q164 := (fun (q160 : Tropic.Good Mist.kit false false q10) => have q161 := (@Iff.mp (Tropic.Good Mist.kit true true q10)
     (Tropic.Good Mist.kit true true q4) q106 (Tropic.Step.of_zero Mist.kit q10 true q160) :); have q162 := (Tropic.Step.prod_sign Mist.kit q3 q4 q6 (@Eq.refl ℝ q6) false true (And.left q69) q161 :);
     (Mist.Rule.bridge_pn q2 q6 true q141 q162 (@Iff.mp _ _ (@Mist.Rule.eq_sign q12 q2 _ q33) (@And.left _ _ (@Mist.Abs.basic _ _ _ q11))) :) :); have q169 := (fun (q159 : Tropic.Good Mist.kit true true q14) => have q167 := (@Iff.mp
     (Tropic.Good Mist.kit true true q14) (Tropic.Good Mist.kit true true q15) (Mist.Rule.eq_sign _ _ true q165) q159 :); (Tropic.Step.prod_nz Mist.kit q3 q10 q15 (@Eq.refl ℝ q15) q49 q164 (Tropic.Step.sign_zero _ _ q166 q167) :) :);
     have q174 := (Tropic.Step.prod_nz Mist.kit q3 q10 q15 rfl q49 q164 :); have q175 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 (Real.log q10)) (Real.log q15)) true
     (Mist.Rule.log_mul _ _ _ rfl q174) :); have q183 := (fun (q178 : Tropic.Good Mist.kit true true q18) => have q179 := (Tropic.Step.of_zero _ _ true (@Iff.mpr _ _ (Tropic.Step.pow_zero_link Mist.kit q4 q16 4 rfl) (@Iff.mp _ _
     (@Tropic.Step.pow_zero_link _ q4 q18 3 rfl) (@Tropic.Step.sign_zero _ q18 (Tropic.Step.pow_even Mist.kit q4 q18 2 rfl) q178))) :); have q180 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q4 q16 2 rfl true) q179 :);
     have q181 := (Tropic.Step.prod_sign Mist.kit q3 q4 q6 (@Eq.refl ℝ q6) false true (And.left q69) q180 :); (Mist.Rule.bridge_pn q2 q6 true q141 q181 (@Iff.mp _ _ (@Mist.Rule.eq_sign q12 q2 _ q33) (@And.left _ _
     (@Mist.Abs.basic _ _ _ q11))) :) :); have q185 := (fun (q151 : ¬q14 ≤ DFunLike.coe (World.v w) q11) => have q157 := (Tropic.Op.orElim _ _ (@And.right _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ q13 q11 qi1))) q151 :);
     have q158 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q17 q14)) (Tropic.Op.eqSub Mist.kit q17 q14) q157 :); have q170 := (Mist.Rule.bridge_np q17 q14 false (Tropic.Step.of_zero _ _ false q158) q169 :);
     have q171 := (Mist.Rule.bridge_lr q17 q16 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q16) (@param_nsmul E w qi1 P hp n)) q170 :); have q172 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q156) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Lin.ofGood _ _ true q19 true _ _ q56 q171) :); have q176 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q14)) false (Mist.Rule.bridge_eq _ _ q158) :);
     have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 20)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q152 q176) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q173 q175) :);
     (Tropic.Lin.finish Mist.kit q20 true q19 true (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.spot_intro Mist.kit q20 18 q19 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 37 1)) 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 20))
     (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 20))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))) (Tropic.Lin.plus _ _ _ _ _ q172 _ q177) 0 (@Tropic.checked _ q20 _ 37 rfl rfl) (Mist.Rule.bridge_s q3 q18 false q47 q183) :) :); have q186 := (@Iff.mp _
     (Tropic.Good Mist.kit true true q99) (Tropic.Op.leSub Mist.kit q14 q12) (Classical.byContradiction q185) :); have q187 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q35 (Mist.Rule.bridge_lr q14 q12 false q186 q169) :);
     have q188 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) q187 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) (@Tropic.Lin.ofGood _ q20 _ q9 _ _ _ q173 q175) :); have q192 := (fun
     (q189 : Tropic.Good Mist.kit true true q2) => have q190 := (Tropic.Step.sign_zero _ _ q166 (@Iff.mp _ _ (Mist.Rule.eq_sign _ _ true q165) (@Mist.Rule.bridge_nn q14 q12 _ q186 (@Iff.mpr _ _ (Mist.Rule.eq_sign _ _ true q33) q189))) :);
     (Tropic.Step.prod_nz Mist.kit q3 q10 q15 (@Eq.refl ℝ q15) q49 q164 q190 :) :); (Tropic.Lin.finish Mist.kit q20 true q9 false (Tropic.Pack.spot (Nat.pow 37 5)) (@Tropic.spot_intro _ _ 5 _ 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot
                                                                                       (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 7)))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12))
                                                                                       (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13)))))))) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))) (Tropic.Lin.plus _ _ _ _ _ q150 _ q188) 0 (@Tropic.checked _ q20 _ 37 rfl rfl)
                                                                                       (Mist.Rule.bridge_sr q2 q6 false q141 q192) :)
   exact Classical.byContradiction q194)

lemma rho_unit {P} (hp : E.rho w P < 1) {n : ℕ} (hn : w.v (n:ℂ) = 1) :
    E.rho w (n • P) = E.rho w P := by
  rw [E.rho_exact w n (by (set_option backward.isDefEq.respectTransparency false in
                           let q2 := rho E w P
                           let q3 := DFunLike.coe (World.v w) (Nat.cast n)
                           let q4 := Tropic.Op.pow Mist.kit q2 4
                           let q5 := Real.log q4
                           let q6 := Tropic.Step.one Mist.kit
                           let q7 := Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q2)
                           let q8 : (Tropic.Basis Mist.kit) := { base := 31, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Tropic.Op.sub Mist.kit
                                                                   (Real.log q3) q5)) (Tropic.fork Mist.kit 3 (fun h => Real.log q3) (Tropic.fork Mist.kit 4 (fun h => q7) fun h => Real.log q6)) }
                           have q9 := Tropic.spot_intro Mist.kit q8 1 (Real.log q2) 31 rfl rfl
                           have q10 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q8 0 q5 31 rfl rfl) _ _ q9 _ _ (Mist.Rule.log_pow q2 4)
                           have q11 := Tropic.spot_intro Mist.kit q8 3 (Real.log q3) 31 rfl rfl
                           have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q8 2 _ 31 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q8 0 q5 31 rfl rfl) _ _ q11 (Tropic.Op.subRow Mist.kit (Real.log q3) q5)
                           have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q12
                           have q14 := Tropic.spot_intro Mist.kit q8 5 (Real.log q6) 31 rfl rfl
                           have q15 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q2)
                           have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q8 4 q7 31 rfl rfl) _ _ q9 _ _ q14 q15
                           have q17 := Tropic.Lin.rzNeg Mist.kit q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) q16
                           have q18 := Tropic.Lin.req _ _ _ _ q11 _ _ q14 (Mist.Rule.eq_log _ q6 hn)
                           have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q17 4) _ q18
                           have q20 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q19)
                           have q27 := fun (q25 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q2)) => @Iff.mp (q2 < 1) _ (Tropic.Op.ltNot Mist.kit q2 q6) hp (@Iff.mpr _ _ (@Tropic.Op.leSub _ q6 q2) q25)
                           have q29 := fun (q24 : Tropic.Good Mist.kit true true q3) => Mist.Rule.bridge_pn q6 q2 false q27 (@And.left _ _ (@rho_basic E w P)) (@Iff.mp _ _ (@Mist.Rule.eq_sign q3 q6 _ hn) q24)
                           have q30 := Tropic.spot_intro Mist.kit q8 2 (Tropic.Op.sub Mist.kit (Real.log q3) q5) 31 rfl rfl
                           have q32 := Tropic.Step.of_zero Mist.kit (Real.log q6) true Real.log_one
                           have q33 := Tropic.Lin.ofGood Mist.kit q8 true q7 true (Real.log q6) (Tropic.Pack.spot (Nat.pow 31 5)) q14 q32
                           have q34 := Tropic.Lin.times Mist.kit q8 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) q33 3
                           have q44 := fun (q1 : ¬q2 ^ 4 < q3) => have q22 := (fun (q21 : ¬Tropic.Op.le Mist.kit q3 q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q4 q3) q21) :); have q23 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                             (Tropic.Op.sub Mist.kit q3 q4)) (Tropic.Op.leSub Mist.kit q3 q4) (Classical.byContradiction q22) :); have q31 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q30 (Mist.Rule.bridge_lr q3 q4 false q23 q29) :);
                             have q35 := (Tropic.Lin.plus Mist.kit q8 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) q31 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) 3) q34 :); have q42 := (fun
                             (q36 : Tropic.Good Mist.kit true true q2) => have q37 := (Tropic.Step.sign_zero Mist.kit q2 (@And.left _ _ (@rho_basic E w P)) q36 :); have q38 := (@Iff.mpr (Tropic.Good Mist.kit false false q4)
                             (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q4 3 rfl) q37 :); have q39 := (Mist.Rule.bridge_nn q3 q4 true q23 (Tropic.Step.of_zero _ _ true q38) :); have q40 := (@Iff.mp
                             (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ q6 true hn) q39 :); (Mist.Rule.bridge_pn q6 q2 false q27 (@And.left _ _ (@rho_basic E w P)) q40 :) :);
                             (Tropic.Lin.finish Mist.kit q8 true q7 true (Tropic.Pack.spot (Nat.pow 31 4)) (@Tropic.spot_intro _ _ 4 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
                                (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 31 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) 3))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q35) 3
                                (@Tropic.checked _ q8 _ 31 rfl rfl) (Mist.Rule.bridge_s q6 q2 false q27 q42) :)
                           exact Classical.byContradiction q44)),hn,one_mul]

lemma rho_grid_unit {P} {n : ℕ} (hn : w.v (n:ℂ) = 1) (h : P ∈ grid n) (ne : P ≠ 0) :
    E.rho w P = 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := rho E w P
   let q5 := Tropic.Step.one Mist.kit
   let q6 := Real.log q2
   let q7 := Tropic.Op.sub Mist.kit q6 (Real.log q5)
   let q8 : (Tropic.Basis Mist.kit) := { base := 9, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) q6) fun h => q6) (Tropic.fork Mist.kit 2 (fun h => Real.log q5) fun h => q7) }
   have q9 := Tropic.spot_intro Mist.kit q8 0 (Tropic.Op.sub Mist.kit (Real.log q5) q6) 9 rfl rfl
   have q10 := Tropic.spot_intro Mist.kit q8 2 (Real.log q5) 9 rfl rfl
   have q11 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro Mist.kit q8 1 q6 9 rfl rfl) _ _ q10 (Tropic.Op.subRow Mist.kit (Real.log q5) q6)
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q8 3 q7 9 rfl rfl) _ _ q10 _ _ (Tropic.spot_intro Mist.kit q8 1 q6 9 rfl rfl) (Tropic.Op.subRow Mist.kit q6 (Real.log q5))
   have q13 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
   let q20 := Tropic.Op.sub Mist.kit q2 q5
   have q21 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true q20) (Tropic.Op.leSub Mist.kit q2 q5) (@And.left _ _ (@And.right _ _ (@rho_basic E w P)))
   have q34 := Iff.mpr (@And.right _ _ (@And.right _ _ (@rho_basic E w _))) (Iff.mp (@mem_grid n P) h)
   have q35 := Tropic.Step.of_zero Mist.kit (rho E w (n • P)) true q34
   have q40 := fun (q1 : ¬q2 = 1) => have q23 := (fun (q19 : Tropic.Good Mist.kit true false q20) => have q22 := (@Iff.mpr (q2 = 1) (Tropic.Good Mist.kit false false q20) (Tropic.Op.eqSub Mist.kit q2 q5)
     (Tropic.Step.sign_zero _ _ q19 q21) :); (Iff.mp (Iff.refl (¬q2 = 1)) q1 q22 :) :); have q25 := (fun (q18 : Tropic.Good Mist.kit true true q5) => Mist.Rule.bridge_pn q2 q5 true q23 q18 (@And.left _ _ (@rho_basic E w P)) :);
     have q32 := (fun (q4 : ¬q2 < 1) => have q16 := (fun (q14 : ¬Tropic.Op.le Mist.kit q5 q2) => have q15 := (@Iff.mpr (q2 < 1) _ (Tropic.Op.ltNot Mist.kit q2 q5) q14 :); (q4 q15 :) :); have q17 := (@Iff.mp _ (Tropic.Good Mist.kit true true
     (Tropic.Op.sub Mist.kit q5 q2)) (Tropic.Op.leSub Mist.kit q5 q2) (Classical.byContradiction q16) :); have q26 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q9 (Mist.Rule.bridge_lr q5 q2 false q17 q25) :);
     have q27 := (Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q26 :); have q30 := (fun (q28 : Tropic.Good Mist.kit true true q2) => Mist.Rule.bridge_pn q2 q5 true q23
     (Mist.Rule.bridge_nn q5 q2 true q17 q28) (@And.left _ _ (@rho_basic E w P)) :); (Tropic.Lin.finish Mist.kit q8 true q7 false (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro _ _ 3 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
     (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) q27 0 (@Tropic.checked _ q8 _ 9 rfl rfl) (Mist.Rule.bridge_sr q2 q5 false q23 q30) :) :);
     have q33 := (@rho_unit _ _ qi1 _ (Classical.byContradiction q32) _ hn :); have q36 := (@Iff.mp (Tropic.Good Mist.kit true true (rho E w (n • P))) (Tropic.Good Mist.kit true true q2) (Mist.Rule.eq_sign _ _ true q33) q35 :);
     have q37 := (Tropic.Step.sign_zero Mist.kit q2 (@And.left _ _ (@rho_basic E w P)) q36 :); have q38 := (Iff.mp (@And.right _ _ (@And.right _ _ (@rho_basic E w P))) q37 :); have q39 := (fun (q3 : ¬False) => Iff.mp (Iff.refl
     (¬P = 0)) ne q38 :); (Classical.byContradiction q39 :)
   exact Decidable.byContradiction q40)

end

lemma rho_grid {P} {n : ℕ} (hn : 0 < n) (h : P ∈ grid n) (ne : P ≠ 0) :
    1 ≤ n * E.rho w P := by
  cases w with
  | inf g =>
    have : NeZero n := ⟨hn.ne'⟩
    rw [rho_inf]
    exact norm_grid (mem_grid.mpr (by rw [← map_nsmul,mem_grid.mp h,map_zero])) (by simpa)
  | fin e =>
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := rho E (World.fin e) P
     let q5 := DFunLike.coe (World.v (World.fin e)) (Nat.cast n)
     let q6 := Tropic.Step.one Mist.kit
     have q7 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) (Tropic.Op.leSub Mist.kit q2 q6) (@And.left _ _ (@And.right _ _ (@rho_basic E _ P)))
     have q8 := Tropic.Op.leSub (Mist.kit : Tropic.Kit) (q6 : Mist.kit.K) ((Nat.cast n) : ℝ)
     have q9 := And.left (World.v_nat_both (World.fin e) _ (LT.lt.ne' hn))
     have q10 := @Iff.mp (@LE.le ℝ _ 1 (Nat.cast n)) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 (@Nat.cast Real Real.instNatCast n))) q8 q9
     let q11 := Tropic.Op.inv Mist.kit (@Nat.cast Real Real.instNatCast n)
     have q12 := @Eq.refl ℝ q11
     have q13 := Tropic.Step.inv_good (Mist.kit : Tropic.Kit) ((Nat.cast n) : ℝ) (q11 : Mist.kit.K) q12 (true : Bool) (true : Bool)
     have q18 := fun (q4 : Tropic.Good Mist.kit false false q5) => have q14 := (Mist.Rule.bridge_nn q11 q5 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q11 q5) (@And.left _ _ (@And.right _ _ (World.v_nat_both (World.fin e) _ (LT.lt.ne' hn)))))
       (Tropic.Step.of_zero Mist.kit q5 true q4) :); have q15 := (Mist.Rule.bridge_nn q6 (Nat.cast n) true q10 (Iff.mp q13 q14) :); have q16 := (Tropic.Step.sign_zero Mist.kit q2 (@And.left _ _ (@rho_basic E _ P))
       (Mist.Rule.bridge_nn q2 q6 true q7 q15) :); have q17 := (Iff.mp (@And.right _ _ (@And.right _ _ (@rho_basic E _ P))) q16 :); (Iff.mp (Iff.refl (¬P = 0)) ne q17 :)
     have q21 := fun (q19 : Tropic.Good Mist.kit false false q2) => have q20 := (Iff.mp (@And.right _ _ (@And.right _ _ (@rho_basic E _ P))) q19 :); (Iff.mp (Iff.refl (¬P = 0)) ne q20 :)
     let q23 := Tropic.Op.pow Mist.kit q2 4
     let q24 := Real.log q23
     let q25 := Real.log q5
     let q26 := Real.log q11
     let q27 := Tropic.Op.add Mist.kit (Real.log (Nat.cast n)) (Real.log q2)
     let q28 := Tropic.Op.mul Mist.kit (@Nat.cast Real Real.instNatCast n) q2
     let q29 := Real.log q28
     let q30 := Tropic.Op.sub Mist.kit q27 q29
     let q31 := Tropic.Op.sub Mist.kit (Real.log q6) q29
     let q32 : (Tropic.Basis Mist.kit) := { base := 75, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q24) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Tropic.Op.sub Mist.kit q25 q24))
                                              (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q25) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log (Nat.cast n))) (Tropic.fork Mist.kit 5 (fun h => Real.log (Nat.cast n))
                                              fun h => Real.log q6))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => q26) (Tropic.fork Mist.kit 8 (fun h => Tropic.Step.zero Mist.kit) fun h => Tropic.Op.sub Mist.kit q26 q25))
       (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q27) fun h => q30) (Tropic.fork Mist.kit 12 (fun h => q29) fun h => q31))) }
     have q33 := Tropic.spot_intro Mist.kit q32 1 (Real.log q2) 75 rfl rfl
     have q34 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q32 0 q24 75 rfl rfl) _ _ q33 _ _ (Mist.Rule.log_pow q2 4)
     have q35 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q32 2 _ 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q32 0 q24 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q32 3 q25 75 rfl rfl) (Tropic.Op.subRow Mist.kit q25 q24)
     have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q34) _ q35
     have q37 := Tropic.spot_intro Mist.kit q32 5 (Real.log (Nat.cast n)) 75 rfl rfl
     have q38 := Tropic.spot_intro Mist.kit q32 8 (Tropic.Step.zero Mist.kit) 75 rfl rfl
     have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q32 7 q26 75 rfl rfl) _ _ q37 _ _ q38 (Mist.Rule.log_inv (Nat.cast n))
     have q40 := Tropic.spot_intro Mist.kit q32 6 (Real.log q6) 75 rfl rfl
     have q41 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log (Nat.cast n))
     have q42 := Tropic.spot_intro Mist.kit q32 4 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log (Nat.cast n))) 75 rfl rfl
     have q43 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q42 _ _ q37 _ _ q40 q41) 3
     have q44 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q39)
     have q45 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q32 _ (@Tropic.Lin.radd _ q32 _ _ q37 _ _ q33 q27 _ (@Tropic.spot_intro _ q32 10 q27 75 rfl rfl) rfl)) 4
     have q46 := Tropic.spot_intro Mist.kit q32 9 (Tropic.Op.sub Mist.kit q26 q25) 75 rfl rfl
     have q47 := Tropic.Lin.radd _ _ _ _ q46 _ _ (Tropic.spot_intro Mist.kit q32 3 q25 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q32 7 q26 75 rfl rfl) (Tropic.Op.subRow Mist.kit q26 q25)
     have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q32 13 q31 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q32 12 q29 75 rfl rfl) _ _ q40 (Tropic.Op.subRow Mist.kit (Real.log q6) q29)
     have q49 := Tropic.Lin.rzNeg Mist.kit q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 13)) (Tropic.Pack.spot (Nat.pow 75 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 6)))) q48
     have q50 := Tropic.Lin.radd Mist.kit q32 q30 (Tropic.Pack.spot (Nat.pow 75 11)) (Tropic.spot_intro Mist.kit q32 11 q30 75 rfl rfl) q29 (Tropic.Pack.spot (Nat.pow 75 12)) (Tropic.spot_intro Mist.kit q32 12 q29 75 rfl rfl) q27
       (Tropic.Pack.spot (Nat.pow 75 10)) (Tropic.spot_intro Mist.kit q32 10 q27 75 rfl rfl) (Tropic.Op.subRow Mist.kit q27 q29)
     have q51 := Tropic.Lin.rzTimes Mist.kit q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 11)) (Tropic.Pack.spot (Nat.pow 75 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 10)))) q50 4
     have q52 := Tropic.Lin.rzPlus _ _ _ q51 _ (Tropic.Lin.rzTimes _ _ _ q49 4)
     have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q47 _ q45) _ q52
     have q54 := Tropic.Lin.ofZero _ _ true q31 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q53)
     have q55 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q56 := Tropic.Lin.ofGood Mist.kit q32 true q31 false (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 75 8)) q38 q55
     have q65 := @Eq.refl ℝ q28
     have q66 := Mist.nnonneg n
     have q67 := And.left (rho_basic E (World.fin e) P)
     have q68 := Tropic.Step.prod_sign (Mist.kit : Tropic.Kit) ((Nat.cast n) : ℝ) (q2 : ℝ) (q28 : Mist.kit.K) q65 (false : Bool) (false : Bool) q66 q67
     have q72 := Tropic.spot_intro Mist.kit q32 2 (Tropic.Op.sub Mist.kit q25 q24) 75 rfl rfl
     have q75 := Tropic.Step.of_zero Mist.kit (Real.log q6) true Real.log_one
     have q84 := Tropic.Step.inv_good (Mist.kit : Tropic.Kit) ((Nat.cast n) : ℝ) (q11 : Mist.kit.K) q12 (false : Bool) (false : Bool)
     have q107 := And.right (And.right (rho_basic E (World.fin e) (n • P)))
     have q108 := Tropic.Step.of_zero Mist.kit (rho E (World.fin e) (n • P)) true (Iff.mpr q107 (Iff.mp (@mem_grid n P) h))
     let q109 := Tropic.Op.mul Mist.kit q5 q2
     have q111 := Tropic.Step.prod_sign Mist.kit q5 q2 q109 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q67
     have q114 := fun (q1 : ¬1 ≤ Nat.cast n * q2) => have q64 := (fun (q62 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q28)) => Iff.mp (@Iff.refl _) q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q6 q28) q62) :); have q71 := (fun
       (q61 : Tropic.Good Mist.kit true true q5) => have q69 := (Mist.Rule.bridge_nn q11 q5 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q11 q5) (@And.left _ _ (@And.right _ _ (World.v_nat_both (World.fin e) _ (LT.lt.ne' hn))))) q61 :);
       have q70 := (Mist.Rule.bridge_nn q6 (Nat.cast n) true q10 (Iff.mp q13 q69) :); (Mist.Rule.bridge_pn q6 q28 false q64 q68 q70 :) :); have q76 := (Mist.Rule.bridge_lr q6 (Nat.cast n) false q10
       (Mist.Rule.bridge_pn q6 q28 false q64 q68) :); have q77 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 4))) (Tropic.Lin.ofGood _ _ true q31 true _ _ q42 q76) 3 :);
       have q78 := (Tropic.Lin.plus Mist.kit q32 true q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 6))) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q40 q75) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 4))) 3) q77 :);
       have q81 := (fun (q79 : Tropic.Good Mist.kit true true q11) => have q80 := (Mist.Rule.bridge_nn q6 (Nat.cast n) true q10 (@Iff.mp _ _ q13 q79) :); (Mist.Rule.bridge_pn q6 q28 false q64 q68 q80 :) :);
       have q82 := (Mist.Rule.bridge_lr q11 q5 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q11 q5) (@And.left _ _ (@And.right _ _ (World.v_nat_both (World.fin e) _ (LT.lt.ne' hn))))) q81 :); have q87 := (fun
       (q83 : Tropic.Good Mist.kit false false (@Nat.cast Real Real.instNatCast n)) => have q85 := (Iff.mp q13 (Tropic.Step.of_zero _ _ true (Iff.mpr q84 q83)) :); (Mist.Rule.bridge_pn q6 q28 false q64 q68 (Mist.Rule.bridge_nn q6
       (Nat.cast n) true q10 q85) :) :); have q105 := (fun (q22 : ¬q2 ^ 4 < q5) => have q59 := (fun (q57 : ¬Tropic.Op.le Mist.kit q5 q23) => q22 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q23 q5) q57) :); have q60 := (@Iff.mp _
       (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q23)) (Tropic.Op.leSub Mist.kit q5 q23) (Classical.byContradiction q59) :); have q73 := (Tropic.Lin.ofGood _ _ true q31 true _ _ q72
       (Mist.Rule.bridge_lr q5 q23 false q60 q71) :); have q74 := (Tropic.Lin.plus Mist.kit q32 true q31 (Tropic.Pack.spot (Nat.pow 75 8)) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2))) q73 :); have q93 := (fun
       (q88 : Tropic.Good Mist.kit false false q2) => have q89 := (@Iff.mpr (Tropic.Good Mist.kit false false q23) (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q23 3 rfl) q88 :);
       have q90 := (Mist.Rule.bridge_nn q5 q23 true q60 (Tropic.Step.of_zero _ _ true q89) :); have q91 := (Mist.Rule.bridge_nn q11 q5 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q11 q5) (@And.left _ _ (@And.right _ _ (World.v_nat_both
       (World.fin e) _ (LT.lt.ne' hn))))) q90 :); have q92 := (Mist.Rule.bridge_nn q6 (Nat.cast n) true q10 (Iff.mp q13 q91) :); (Mist.Rule.bridge_pn q6 q28 false q64 q68 q92 :) :); have q94 := (Tropic.Step.prod_nz (Mist.kit : Tropic.Kit)
       ((Nat.cast n) : ℝ) (q2 : ℝ) (q28 : Mist.kit.K) q65 q87 q93 :); have q95 := (Tropic.Step.of_zero Mist.kit q30 true (Mist.Rule.log_mul _ _ _ rfl q94) :); have q96 := (Tropic.Lin.ofGood _ _ _ q31 _ _ _
       (Tropic.spot_intro Mist.kit q32 11 q30 75 rfl rfl) q95 :); have q97 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11))) q96 4 :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 75 9))) (Tropic.Lin.ofGood _ _ true q31 true _ _ q46 q82) _ q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q54 _ q74) _ (Tropic.Lin.plus _ _ _ _ _ q78 _ q98) :); have q103 := (fun
       (q100 : Tropic.Good Mist.kit true true q28) => have q101 := (Tropic.Step.sign_zero _ _ q68 q100 :); (Tropic.Step.prod_nz (Mist.kit : Tropic.Kit) ((Nat.cast n) : ℝ) (q2 : ℝ) (q28 : Mist.kit.K) q65 q87 q93 q101 :) :);
       (Tropic.Lin.finish Mist.kit q32 true q31 true (Tropic.Pack.spot (Nat.pow 75 13)) (@Tropic.spot_intro _ _ 13 _ 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 1)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 2))
       (Tropic.Pack.spot (Nat.pow 75 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 4)) (Tropic.Pack.spot (Nat.pow 75 5)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 6)))) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 7)) (Tropic.Pack.spot (Nat.pow 75 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 8))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 9)) (Tropic.Pack.spot (Nat.pow 75 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 7)))) (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 5)) (Tropic.Pack.spot (Nat.pow 75 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 10))))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 11)) (Tropic.Pack.spot (Nat.pow 75 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 10)))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 75 13)) (Tropic.Pack.spot (Nat.pow 75 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 6))))) 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 8)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 75 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 6))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 4))) 3)) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 75 9))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11))) 4)))) q99 3 (@Tropic.checked _ q32 _ 75 rfl rfl) (Mist.Rule.bridge_s q6 q28 false q64 q103) :) :);
       have q106 := (@rho_exact _ _ (@World.instUltraComplexVFin qi1 e) _ _ (Classical.byContradiction q105) :); have q110 := (@Iff.mp (Tropic.Good Mist.kit true true (rho E (World.fin e) (n • P))) (Tropic.Good Mist.kit true true q109)
       (Mist.Rule.eq_sign _ _ true q106) q108 :); have q112 := (Tropic.Step.prod_nz Mist.kit q5 q2 q109 (@Eq.refl ℝ q109) q18 q21 (Tropic.Step.sign_zero _ _ q111 q110) :); (Classical.byContradiction (fun (q3 : ¬False) => q112) :)
     exact Decidable.byContradiction q114)

variable {p : Nat.Primes} (e : ℂ ≃+* Cp p)

lemma rho_exact_deep {P} (hp : E.rho (.fin e) P ^ 4 < (p.val:ℝ)⁻¹) (n : ℕ) :
    E.rho (.fin e) (n • P) = (World.fin e).v (n:ℂ) * E.rho (.fin e) P := by
  have pp := p.prop.one_lt
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · simp
    by_cases d : p.val ∣ n
    · obtain ⟨m,rfl⟩ := d
      have lt : m < p.val*m := lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left hn) pp
      rw [mul_smul, rho_exact, ih m lt,Nat.cast_mul,map_mul,mul_assoc]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := rho E (World.fin e) (m • P)
       let q3 := DFunLike.coe (World.v (World.fin e)) (Nat.cast p.val)
       let q4 := Tropic.Op.pow Mist.kit q2 4
       let q5 := Real.log q4
       let q6 := Real.log q2
       let q7 := Real.log q3
       let q8 := rho E (World.fin e) P
       let q9 := Tropic.Op.pow Mist.kit q8 4
       let q10 := Real.log q9
       let q11 := Tropic.Op.inv Mist.kit (@Nat.cast Real Real.instNatCast (@Subtype.val Nat (fun (p : Nat) => Nat.Prime p) p))
       let q12 := Tropic.Op.sub Mist.kit (Real.log q11) q10
       let q13 := World.loss (World.fin e) (Nat.cast m)
       let q14 := Tropic.Op.add Mist.kit (Real.log q13) (Real.log q8)
       let q15 := Tropic.Op.mul Mist.kit q13 q8
       let q16 := Real.log q15
       let q17 := Tropic.Op.sub Mist.kit q14 q16
       let q18 := Tropic.Step.one Mist.kit
       let q19 : (Tropic.Basis Mist.kit) := { base := 77, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => q6) fun h => Tropic.Op.sub Mist.kit q7 q5))
                                                (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q7) fun h => q10) (Tropic.fork Mist.kit 5 (fun h => Real.log q8) fun h => q12))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7
         (fun h => Real.log q11) (Tropic.fork Mist.kit 8 (fun h => Real.log q13) fun h => q14)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q17) fun h => q16) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit q6 q16)
         fun h => Real.log q18))) }
       have q20 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q19 0 q5 77 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 1 q6 77 rfl rfl) _ _ (Mist.Rule.log_pow q2 4)
       have q21 := Tropic.spot_intro Mist.kit q19 2 (Tropic.Op.sub Mist.kit q7 q5) 77 rfl rfl
       have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro Mist.kit q19 0 q5 77 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 3 q7 77 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q5)
       have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q22
       have q24 := Tropic.spot_intro Mist.kit q19 5 (Real.log q8) 77 rfl rfl
       have q25 := Tropic.Lin.rscale Mist.kit q19 q10 (Tropic.Pack.spot (Nat.pow 77 4)) (Tropic.spot_intro Mist.kit q19 4 q10 77 rfl rfl) (Real.log q8) (Tropic.Pack.spot (Nat.pow 77 5)) q24 1 4 (Mist.Rule.log_pow q8 4)
       have q26 := Tropic.spot_intro Mist.kit q19 7 (Real.log q11) 77 rfl rfl
       have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q19 6 q12 77 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 4 q10 77 rfl rfl) _ _ q26 (Tropic.Op.subRow Mist.kit (Real.log q11) q10)
       have q28 := Tropic.Lin.rzNeg Mist.kit q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 6)) (Tropic.Pack.spot (Nat.pow 77 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 7)))) q27
       have q29 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q28)
       have q30 := Tropic.Lin.radd Mist.kit q19 q17 (Tropic.Pack.spot (Nat.pow 77 10)) (Tropic.spot_intro Mist.kit q19 10 q17 77 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 77 11)) (Tropic.spot_intro Mist.kit q19 11 q16 77 rfl rfl) q14
         (Tropic.Pack.spot (Nat.pow 77 9)) (Tropic.spot_intro Mist.kit q19 9 q14 77 rfl rfl) (Tropic.Op.subRow Mist.kit q14 q16)
       have q31 := Tropic.Lin.rzNeg Mist.kit q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 10)) (Tropic.Pack.spot (Nat.pow 77 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 9)))) q30
       have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q19 _ (@Tropic.Lin.radd _ q19 _ _ (@Tropic.spot_intro _ q19 8 _ 77 rfl rfl) _ _ q24 q14 _ (@Tropic.spot_intro _ q19 9 q14 77 rfl rfl) rfl) 4) _
         (Tropic.Lin.rzTimes _ _ _ q31 4)
       have q33 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q19 3 q7 77 rfl rfl) _ _ q26 (Mist.Rule.eq_log _ _ (@World.v_p p e))
       have q34 := Tropic.spot_intro Mist.kit q19 8 (Real.log q13) 77 rfl rfl
       have q35 := Tropic.spot_intro Mist.kit q19 13 (Real.log q18) 77 rfl rfl
       have q36 := @World.loss_ultra _ (@World.instUltraComplexVFin p e) (Nat.cast m)
       have q37 := Tropic.Lin.req Mist.kit q19 (Real.log q13) (Tropic.Pack.spot (Nat.pow 77 8)) q34 (Real.log q18) (Tropic.Pack.spot (Nat.pow 77 13)) q35 (Mist.Rule.eq_log _ q18 q36)
       have q38 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q37) 4
       have q39 := Tropic.spot_intro Mist.kit q19 12 (Tropic.Op.sub Mist.kit q6 q16) 77 rfl rfl
       have q40 := Tropic.Lin.radd _ _ _ _ q39 _ _ (Tropic.spot_intro Mist.kit q19 11 q16 77 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 1 q6 77 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q16)
       have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q40 4) _ (Tropic.Lin.rzPlus _ _ _ q33 _ q38)
       have q42 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q41)
       have q49 := fun (q47 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q9)) => Iff.mp (Tropic.Op.ltNot Mist.kit q9 q11) hp (@Iff.mpr _ _ (@Tropic.Op.leSub _ q11 q9) q47)
       have q51 := fun (q46 : Tropic.Good Mist.kit true true q3) => Mist.Rule.bridge_pn q11 q9 false q49 (Tropic.Step.pow_even Mist.kit q8 q9 2 rfl) (@Iff.mp _ _ (@Mist.Rule.eq_sign q3 q11 _ (@World.v_p p e)) q46)
       have q54 := Tropic.Step.of_zero Mist.kit (Real.log q18) true Real.log_one
       have q55 := Tropic.Lin.times Mist.kit q19 true q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 13))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q35 q54) 4
       have q57 := @Mist.Ultra.nat _ _ _ (@World.instUltraComplexVFin p e) p.val
       have q58 := @Iff.mp (DFunLike.coe (World.v (World.fin e)) (Nat.cast p.val) ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q18)) (Tropic.Op.leSub Mist.kit q3 q18) q57
       have q62 := fun (q56 : Tropic.Good Mist.kit false false q13) => have q59 := (@Iff.mp (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q18) (Mist.Rule.eq_sign _ q18 true q36)
         (Tropic.Step.of_zero Mist.kit q13 true q56) :); have q60 := (@Iff.mp (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q11) (Mist.Rule.eq_sign _ _ true (@World.v_p p e))
         (Mist.Rule.bridge_nn q3 q18 true q58 q59) :); (Mist.Rule.bridge_pn q11 q9 false q49 (Tropic.Step.pow_even Mist.kit q8 q9 2 rfl) q60 :)
       have q65 := @Iff.mp (q8 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q18)) (Tropic.Op.leSub Mist.kit q8 q18) (@And.left _ _ (@And.right _ _ (@rho_basic E _ P)))
       have q67 := fun (q64 : ¬Tropic.Good Mist.kit true false q18) => Mist.Rule.bridge_np q8 q18 true q65 q64 (@And.left _ _ (@rho_basic E _ P))
       have q68 := @Iff.mpr (Tropic.Good Mist.kit true false q13) (Tropic.Good Mist.kit true false q18) (Mist.Rule.eq_sign _ q18 false q36) (Classical.byContradiction q67)
       have q101 := fun (q1 : ¬q2 ^ 4 < q3) => have q44 := (fun (q43 : ¬Tropic.Op.le Mist.kit q3 q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q4 q3) q43) :); have q45 := (@Iff.mp _ (Tropic.Good Mist.kit true true
         (Tropic.Op.sub Mist.kit q3 q4)) (Tropic.Op.leSub Mist.kit q3 q4) (Classical.byContradiction q44) :); have q52 := (Tropic.Lin.ofGood _ _ true q12 true _ _ q21 (Mist.Rule.bridge_lr q3 q4 false q45 q51) :);
         have q53 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 2))) q52 :); have q76 := (fun (q63 : Tropic.Good Mist.kit false false q8) =>
         have q69 := (Tropic.Step.prod_sign _ _ _ q15 rfl _ _ q68 (Tropic.Step.of_zero Mist.kit q8 true q63) :); have q70 := (Mist.Rule.bridge_nn q2 q15 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q15) (@rho_nsmul E _ m P)) q69 :);
         have q71 := (Tropic.Step.sign_zero Mist.kit q2 (@And.left _ _ (@rho_basic E _ _)) q70 :); have q72 := (@Iff.mpr (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false q2)
         (Tropic.Step.pow_zero_link Mist.kit q2 q4 3 rfl) q71 :); have q73 := (Mist.Rule.bridge_nn q3 q4 true q45 (Tropic.Step.of_zero _ _ true q72) :); have q74 := (@Iff.mp (Tropic.Good Mist.kit true true q3)
         (Tropic.Good Mist.kit true true q11) (Mist.Rule.eq_sign _ _ true (@World.v_p p e)) q73 :); (Mist.Rule.bridge_pn q11 q9 false q49 (Tropic.Step.pow_even Mist.kit q8 q9 2 rfl) q74 :) :);
         have q77 := (Tropic.Step.prod_nz Mist.kit q13 q8 q15 rfl q62 q76 :); have q78 := (Tropic.Step.of_zero Mist.kit q17 false (Mist.Rule.log_mul _ _ _ rfl q77) :); have q79 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
         (Tropic.spot_intro Mist.kit q19 10 q17 77 rfl rfl) q78 :); have q80 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 77 10)) q79 4 :); have q87 := (fun (q81 : Tropic.Good Mist.kit true true q2) =>
         have q82 := (Tropic.Step.sign_zero Mist.kit q2 (@And.left _ _ (@rho_basic E _ _)) q81 :); have q83 := (@Iff.mpr (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false q2)
         (Tropic.Step.pow_zero_link Mist.kit q2 q4 3 rfl) q82 :); have q84 := (Mist.Rule.bridge_nn q3 q4 true q45 (Tropic.Step.of_zero _ _ true q83) :); have q85 := (@Iff.mp (Tropic.Good Mist.kit true true q3)
         (Tropic.Good Mist.kit true true q11) (Mist.Rule.eq_sign _ _ true (@World.v_p p e)) q84 :); (Mist.Rule.bridge_pn q11 q9 false q49 (Tropic.Step.pow_even Mist.kit q8 q9 2 rfl) q85 :) :); have q88 := (Mist.Rule.bridge_lr q2 q15 false
         (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q15) (@rho_nsmul E _ m P)) q87 :); have q89 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 12))) (Tropic.Lin.ofGood _ _ true q12 true _ _ q39 q88) 4 :);
         have q90 := (Tropic.Lin.plus Mist.kit q19 true q12 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 13))) 4) q55 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 77 10)) 4) (Tropic.Pack.times
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 12))) 4)) (Tropic.Lin.plus _ _ _ _ _ q80 _ q89) :); have q99 := (fun (q91 : Tropic.Good Mist.kit true true q9) => have q92 := (Tropic.Step.of_zero Mist.kit q8 true (@Iff.mp _ _
         (@Tropic.Step.pow_zero_link _ q8 q9 3 rfl) (@Tropic.Step.sign_zero _ q9 (Tropic.Step.pow_even Mist.kit q8 q9 2 rfl) q91)) :); have q93 := (Mist.Rule.bridge_nn q2 q15 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q15)
         (@rho_nsmul E _ m P)) (Tropic.Step.prod_sign _ _ _ q15 rfl _ _ q68 q92) :); have q94 := (Tropic.Step.sign_zero Mist.kit q2 (@And.left _ _ (@rho_basic E _ _)) q93 :); have q95 := (@Iff.mpr (Tropic.Good Mist.kit false false q4)
         (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q4 3 rfl) q94 :); have q96 := (Mist.Rule.bridge_nn q3 q4 true q45 (Tropic.Step.of_zero _ _ true q95) :); have q97 := (@Iff.mp
         (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q11) (Mist.Rule.eq_sign _ _ true (@World.v_p p e)) q96 :); (Mist.Rule.bridge_pn q11 q9 false q49 (Tropic.Step.pow_even Mist.kit q8 q9 2 rfl) q97 :) :);
         (Tropic.Lin.finish Mist.kit q19 true q12 true (Tropic.Pack.spot (Nat.pow 77 6)) (@Tropic.spot_intro _ _ 6 _ 77 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 77 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 77 1)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 2))
            (Tropic.Pack.spot (Nat.pow 77 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 77 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times
            (Tropic.Pack.spot (Nat.pow 77 5)) 4))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 6)) (Tropic.Pack.spot (Nat.pow 77 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 7)))))))
            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 8)) (Tropic.Pack.spot (Nat.pow 77 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 9)))) 4)
            (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 10)) (Tropic.Pack.spot (Nat.pow 77 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 9))))) 4)) (Tropic.Pack.plus
            (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 12)) (Tropic.Pack.spot (Nat.pow 77 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 1)))) 4) (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.spot (Nat.pow 77 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 7)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 8)) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 77 13))))) 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 13))) 4) (Tropic.Pack.plus (Tropic.Pack.times
            (Tropic.Pack.spot (Nat.pow 77 10)) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 12))) 4)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q90) 0 (@Tropic.checked _ q19 _ 77 rfl rfl)
            (Mist.Rule.bridge_s q11 q9 false q49 q99) :)
       exact Classical.byContradiction q101)
    · exact E.rho_exact _ _ (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := DFunLike.coe (World.v (World.fin e)) (Nat.cast n)
                                 let q3 : ℝ := Nat.cast p.val
                                 let q4 := Real.log q2
                                 let q5 := Tropic.Op.pow Mist.kit (rho E (World.fin e) P) 4
                                 let q6 := Real.log q5
                                 let q7 := Tropic.Op.inv Mist.kit q3
                                 let q8 := Real.log q7
                                 let q9 := Tropic.Op.sub Mist.kit q8 q6
                                 let q10 := Tropic.Step.one Mist.kit
                                 let q11 : (Tropic.Basis Mist.kit) := { base := 25, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit q4 q6) fun h => q6) (Tropic.fork Mist.kit 2
                                                                          (fun h => q4) (Tropic.fork Mist.kit 3 (fun h => q8) fun h => Real.log q3))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Step.zero Mist.kit)
                                   (Tropic.fork Mist.kit 6 (fun h => q9) fun h => Real.log q10)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Real.log (Mist.Rule.nat 1)) (Real.log q10)) (Tropic.fork Mist.kit 9 (fun h =>
                                   Real.log (Mist.Rule.nat 1)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 1))))) }
                                 have q12 := Tropic.spot_intro Mist.kit q11 4 (Real.log q3) 25 rfl rfl
                                 have q13 := Tropic.spot_intro Mist.kit q11 5 (Tropic.Step.zero Mist.kit) 25 rfl rfl
                                 have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q11 3 q8 25 rfl rfl) _ _ q12 _ _ q13 (Mist.Rule.log_inv q3)
                                 have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q11 6 q9 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q11 1 q6 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q11 3 q8 25 rfl rfl)
                                   (Tropic.Op.subRow Mist.kit q8 q6)
                                 have q16 := Tropic.Lin.rzNeg Mist.kit q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) q15
                                 have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q16
                                 have q18 := Tropic.spot_intro Mist.kit q11 0 (Tropic.Op.sub Mist.kit q4 q6) 25 rfl rfl
                                 have q19 := Tropic.Lin.radd _ _ _ _ q18 _ _ (Tropic.spot_intro Mist.kit q11 1 q6 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q11 2 q4 25 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q6)
                                 have q20 := Tropic.spot_intro Mist.kit q11 7 (Real.log q10) 25 rfl rfl
                                 have q21 := Mist.Rule.eq_log _ q10 (@Iff.mpr _ _ (@World.v_nat_unit p e n) d)
                                 have q22 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q11 2 q4 25 rfl rfl) _ _ q20 q21
                                 have q23 := Tropic.spot_intro Mist.kit q11 9 (Real.log (Mist.Rule.nat 1)) 25 rfl rfl
                                 have q24 := Tropic.Op.subRow Mist.kit (Real.log (Mist.Rule.nat 1)) (Real.log q10)
                                 have q25 := Tropic.spot_intro Mist.kit q11 8 (Tropic.Op.sub Mist.kit (Real.log (Mist.Rule.nat 1)) (Real.log q10)) 25 rfl rfl
                                 have q26 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q25 _ _ q20 _ _ q23 q24)
                                 have q27 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 1))
                                 have q28 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q11 10 _ 25 rfl rfl) _ _ q23 _ _ q12 q27
                                 have q29 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzNeg _ _ _ q28)
                                 have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q17) _ (Tropic.Lin.rzPlus _ _ _ q22 _ q29)
                                 have q31 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                 have q36 := Mist.Rule.eq_sign _ q10 true (@Iff.mpr _ _ (@World.v_nat_unit p e n) d)
                                 have q38 := fun (q35 : Tropic.Good Mist.kit true true q2) => have q37 := (@Iff.mp (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) q36 q35 :); (Tropic.Step.pos_one _ q37 :)
                                 have q42 := Tropic.Step.of_zero Mist.kit (Real.log q10) false Real.log_one
                                 have q43 := Tropic.Lin.times Mist.kit q11 true q9 (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q20 q42) 2
                                 have q45 := @Mist.DiscreteLift.lt ℕ Nat.instLinearOrder Mist.liftN 1 p.val
                                 have q48 := fun (q44 : Not (Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat (nat_lit 1))))) => have q46 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3
                                   (Mist.Rule.nat (nat_lit 1)))) (Tropic.Op.leSub Mist.kit q3 (Mist.Rule.nat 1)) (Tropic.Step.sign_cover _ _ q44) :);
                                   (@Iff.mp (Mist.liftN.f 1 < Mist.liftN.f p.val) _ (Tropic.Op.ltNot Mist.kit (Mist.Rule.nat 1) q3) (Iff.mp q45 pp) q46 :)
                                 have q49 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Mist.Rule.nat 1) q10) false Mist.Rule.nat_one
                                 have q50 := Mist.Rule.bridge_np (Mist.Rule.nat 1) q10 false q49 (Tropic.Step.pos_one Mist.kit)
                                 have q51 := Mist.Rule.bridge_l q3 (Mist.Rule.nat 1) false (Classical.byContradiction q48) q50
                                 have q52 := Tropic.spot_intro Mist.kit q11 10 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 1))) 25 rfl rfl
                                 have q53 := Mist.Rule.bridge_eq (Mist.Rule.nat 1) q10 Mist.Rule.nat_one
                                 have q54 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log (Mist.Rule.nat 1)) (Real.log q10)) false q53
                                 have q55 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q25 q54) (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Lin.ofGood _ _ true q9 false _ _ q52 q51)
                                 have q56 := Tropic.Lin.plus Mist.kit q11 true q9 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 7)) 2) q43 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 10))) q55
                                 have q59 := fun (q57 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q5)) => Iff.mp (Tropic.Op.ltNot Mist.kit q5 q7) hp (@Iff.mpr _ _ (@Tropic.Op.leSub _ q7 q5) q57)
                                 have q64 := fun (q1 : ¬rho E (World.fin e) P ^ 4 < q2) => have q33 := (fun (q32 : ¬Tropic.Op.le Mist.kit q2 q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q5 q2) q32) :); have q34 := (@Iff.mp _
                                   (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5)) (Tropic.Op.leSub Mist.kit q2 q5) (Classical.byContradiction q33) :); have q39 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q18
                                   (Mist.Rule.bridge_lr q2 q5 false q34 q38) :); have q40 := (Tropic.Lin.plus Mist.kit q11 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q13 q31)
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q30) _ q40 :); have q62 := (fun
                                   (q60 : Tropic.Good Mist.kit true true q5) => Tropic.Step.pos_one _ (@Iff.mp _ _ q36 (@Mist.Rule.bridge_nn q2 q5 _ q34 q60)) :);
                                   (Tropic.Lin.finish Mist.kit q11 true q9 true (Tropic.Pack.spot (Nat.pow 25 6)) (@Tropic.spot_intro _ _ 6 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot
                                      (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 9)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))))) (Tropic.Pack.plus
                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 7)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q56) 0
                                      (@Tropic.checked _ q11 _ 25 rfl rfl) (Mist.Rule.bridge_s q7 q5 false q59 q62) :)
                                 exact Classical.byContradiction q64))

lemma rho_tors {P} (ne : P ≠ 0) (ht : IsOfFinAddOrder P) :
    (p.val:ℝ)⁻¹ ≤ E.rho (.fin e) P ^ 4 := by
  by_contra! lt
  have h := E.rho_exact_deep e lt (addOrderOf P)
  rw [addOrderOf_nsmul_eq_zero,rho_zero] at h
  (set_option backward.isDefEq.respectTransparency false in
   let q3 := DFunLike.coe (World.v (World.fin e)) (Nat.cast (addOrderOf P))
   let q4 := rho E (World.fin e) P
   have q5 := Tropic.Op.leSub Mist.kit q4 (Tropic.Step.one Mist.kit)
   have q6 := @Iff.mp (q4 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 (Tropic.Step.one Mist.kit))) q5 (@And.left _ _ (@And.right _ _ (@rho_basic E _ P)))
   let q7 : ℝ := Nat.cast (addOrderOf P)
   have q8 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q7
   have q9 := World.v_nat_both (World.fin e) _ (LT.lt.ne' (IsOfFinAddOrder.addOrderOf_pos ht))
   have q10 := @Iff.mp (1 ≤ q7) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q7)) q8 (And.left q9)
   have q11 := Tropic.Step.inv_good Mist.kit q7 (Tropic.Op.inv Mist.kit q7) rfl true true
   have q12 := Tropic.Op.leSub Mist.kit (Tropic.Op.inv Mist.kit q7) q3
   have q13 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Op.inv Mist.kit q7) q3)) q12 (@And.left _ _ (@And.right _ _ q9))
   have q19 := fun (q2 : Tropic.Good Mist.kit false false q3) => have q14 := (Mist.Rule.bridge_nn (Tropic.Op.inv Mist.kit q7) q3 true q13 (Tropic.Step.of_zero Mist.kit q3 true q2) :); have q15 := (Mist.Rule.bridge_nn
     (Tropic.Step.one Mist.kit) q7 true q10 (Iff.mp q11 q14) :); have q16 := (Mist.Rule.bridge_nn q4 (Tropic.Step.one Mist.kit) true q6 q15 :); have q17 := (Tropic.Step.sign_zero Mist.kit q4 (@And.left _ _ (@rho_basic E _ P)) q16 :);
     have q18 := (Iff.mp (@And.right _ _ (@And.right _ _ (@rho_basic E _ P))) q17 :); (Iff.mp (Iff.refl (¬P = 0)) ne q18 :)
   have q22 := fun (q20 : Tropic.Good Mist.kit false false q4) => have q21 := (Iff.mp (@And.right _ _ (@And.right _ _ (@rho_basic E _ P))) q20 :); (Iff.mp (Iff.refl (¬P = 0)) ne q21 :)
   have q23 := Tropic.Step.prod_sign Mist.kit q3 q4 (Tropic.Op.mul Mist.kit q3 q4) rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@rho_basic E _ P))
   have q24 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q25 := Mist.Rule.eq_sign (Tropic.Step.zero Mist.kit) _ true h
   have q26 := @Iff.mp (Tropic.Good Mist.kit true true (Tropic.Step.zero Mist.kit)) (Tropic.Good Mist.kit true true (Tropic.Op.mul Mist.kit q3 q4)) q25 q24
   have q27 := Tropic.Step.prod_nz Mist.kit q3 q4 (Tropic.Op.mul Mist.kit q3 q4) (@Eq.refl ℝ (Tropic.Op.mul Mist.kit q3 q4)) q19 q22 (Tropic.Step.sign_zero _ _ q23 q26)
   exact Classical.byContradiction (fun (q1 : ¬False) => q27))

end OAI.NumberTheory.RankCircuits.EC.Model
