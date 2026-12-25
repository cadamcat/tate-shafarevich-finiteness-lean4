-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Portal

/-!
# Binary products preserve boundedness for realification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX HX.Obj Curve
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  [C.Compact] [R.Graded]
  {X Y : C.Obj} {X' Y' : HPrime → H.Obj} {a : R.Bundle X X'} {b : R.Bundle Y Y'}

theorem Fits.prod (h : Fits a) (k : Fits b) : Fits (a.prod b) where
  dim := by rw [dim_prod]; (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q3 := Obj.dim X + Obj.dim Y
                            have q5 := @Scale.instIsStrictOrderedRingR G
                            let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
                            let q7 := Tropic.Step.one q6
                            have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                            let q11 := Tropic.Step.two q6
                            have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Obj.dim Y) fun h => Obj.dim X) }) 3 (Obj.dim X) 7 rfl rfl
                            have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Obj.dim Y) fun h => Obj.dim X) }) 2 (Obj.dim Y) 7 rfl rfl
                            have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Obj.dim Y) fun h => Obj.dim X) }) 1 q3 7 rfl rfl
                            have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (@Eq.refl (Scale.R G) q3)
                            have q16 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q15)
                            have q25 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Obj.dim Y) fun h => Obj.dim X) }) 0 q7 7 rfl rfl
                            have q28 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Obj.dim Y) fun h => Obj.dim X) }) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                            have q30 := fun (q1 : ¬Grow 2 q3 1) => have q20 := (fun (q17 : Tropic.Cmp q6 q11 q3 (Obj.dim X)) => have q18 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q11 q11 _ _ q12 q7 _
                              (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) (@dim G κ C κH H t R X X' a h) (@Tropic.Step.cmp_link q6 q11 q3 _ q17 (@Tropic.Step.cmp_z q6 q11 q3 q7 q1)) (@Tropic.Mag.rootMark q6 q11)) _
                              (@Tropic.Mag.weak q6 _ q11 q11 q3 _ q14 _ _ q12 q17 (@Tropic.Step.cmp_z q6 q11 q3 q7 q1) (@Tropic.Mag.rootMark q6 q11)) :); have q19 := (Tropic.Mag.forceOut _ _ _ q11 _ _
                              (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) _ _ q14 q1 q9 _ q18 (@Tropic.checked q6 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q19 :) :); have q23 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3 (Obj.dim Y)) =>
                              have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q20) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q10) :);
                              (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q16 _ q21) 0 (@Tropic.checked q6 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :) :);
                              have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :); have q26 := (Tropic.Mag.weak _ _ _ q11 _ _ q13 _ _ q25 (dim k) q24
                              (Tropic.Mag.rootMark q6 q11) :); have q27 := (Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q6 _ q11 q11 q3 _ q14 _ _ q13 (Classical.byContradiction q23) (Tropic.Step.cmp_z q6 q11 q3 q7 q1)
                              (Tropic.Mag.rootMark q6 q11)) :); have q29 := (Tropic.Mag.forceOut _ _ _ q11 _ _ q25 _ _ q14 q1 q9 _ q27 q28 :); (Tropic.Mag.finish _ _ q29 :)
                            exact Classical.byContradiction q30)
  vol := by (set_option backward.isDefEq.respectTransparency false in
             rename_i qi1 qi2
             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
             let q6 := Scale.R.val (Bundle.vol (Bundle.prod a b))
             let q9 := Tropic.Step.two q5
             have q10 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))))
                                                   (Tropic.fork q5 3 (fun h => Scale.R.val (Bundle.vol a)) (Tropic.fork q5 4 (fun h => Scale.R.val (Bundle.vol b)) fun h => Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))) }) 3
               (Scale.R.val (Bundle.vol a)) 11 rfl rfl
             have q11 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))))
                                                   (Tropic.fork q5 3 (fun h => Scale.R.val (Bundle.vol a)) (Tropic.fork q5 4 (fun h => Scale.R.val (Bundle.vol b)) fun h => Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))) }) 4
               (Scale.R.val (Bundle.vol b)) 11 rfl rfl
             have q12 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))))
                                                   (Tropic.fork q5 3 (fun h => Scale.R.val (Bundle.vol a)) (Tropic.fork q5 4 (fun h => Scale.R.val (Bundle.vol b)) fun h => Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))) }) 5
               (Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b)) 11 rfl rfl
             have q13 := @Eq.refl (Hy ℝ) (Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))
             have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q13)
             have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) _ _ q12 q6 _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) (@Tropic.Op.subRow q5 q6 _))
             have q16 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
             have q19 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))))
                                                   (Tropic.fork q5 3 (fun h => Scale.R.val (Bundle.vol a)) (Tropic.fork q5 4 (fun h => Scale.R.val (Bundle.vol b)) fun h => Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))) }) 0
               (Tropic.Step.one q5) 11 rfl rfl
             have q20 := @Iff.mp _ (Tropic.Cmp q5 2 (Scale.R.val (Bundle.vol a)) (Tropic.Step.one q5)) (@RTrop.grow G 2 (Bundle.vol a) 1) (vol h)
             have q23 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))))
                                                   (Tropic.fork q5 3 (fun h => Scale.R.val (Bundle.vol a)) (Tropic.fork q5 4 (fun h => Scale.R.val (Bundle.vol b)) fun h => Scale.R.val (Bundle.vol a) + Scale.R.val
               (Bundle.vol b))) }) 1 q6 11 rfl rfl
             have q24 := @Bundle.vol_prod _ _ _ _ _ _ _ X Y X' Y' qi1 qi2 a b (Roof.fast t)
             have q25 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.h) (Tropic.Step.one q5) (q6 - (Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b)))) (@Iff.refl _) q24
             have q26 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))))
                                                (Tropic.fork q5 3 (fun h => Scale.R.val (Bundle.vol a)) (Tropic.fork q5 4 (fun h => Scale.R.val (Bundle.vol b)) fun h => Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))) })
               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
               (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
             have q32 := @Iff.mp _ (Tropic.Cmp q5 2 (Scale.R.val (Bundle.vol b)) (Tropic.Step.one q5)) (@RTrop.grow G 2 (Bundle.vol b) 1) (vol k)
             have q37 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))))
                                                   (Tropic.fork q5 3 (fun h => Scale.R.val (Bundle.vol a)) (Tropic.fork q5 4 (fun h => Scale.R.val (Bundle.vol b)) fun h => Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))) }) 2
               (q6 - (Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))) 11 rfl rfl
             have q44 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))))
                                                (Tropic.fork q5 3 (fun h => Scale.R.val (Bundle.vol a)) (Tropic.fork q5 4 (fun h => Scale.R.val (Bundle.vol b)) fun h => Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))) })
               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
               (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
             have q46 := fun (q1 : ¬Grow 2 (Bundle.vol (Bundle.prod a b)) 1) => have q7 := (fun (q3 : Tropic.Cmp q5 2 q6 (Tropic.Step.one q5)) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q3) :); have q28 := (fun (q17 : Tropic.Cmp q5 q9 q6
               (Scale.R.val (Bundle.vol a))) => have q18 := (Tropic.Step.cmp_link _ _ _ _ q17 (Tropic.Step.cmp_z _ _ _ _ q7) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q19 q20 q18 (Tropic.Mag.rootMark q5 2) :);
               have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _ q10 q17 (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 2) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q23 q7
               (Tropic.Step.cmp_z _ _ _ _ q25) _ (Tropic.Mag.plus _ _ _ _ q21 _ q22) q26 :); (Tropic.Mag.finish _ _ q27 :) :); have q29 := (Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.spot (Nat.pow 11 3))
               (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q28) :); have q36 := (fun (q30 : Tropic.Cmp q5 q9 q6 (Scale.R.val (Bundle.vol b))) => have q31 := (Tropic.Step.cmp_link _ _ _ _ q30 (Tropic.Step.cmp_z _ _ _ _ q7) :);
               have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q19 q32 q31 (Tropic.Mag.rootMark q5 2) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q11 q30 (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 2) :);
               have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q23 q7 (Tropic.Step.cmp_z _ _ _ _ q25) _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) (@Tropic.checked q5 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :); have q40 := (fun
               (q8 : ¬Tropic.Cmp q5 q9 q6 (q6 - (Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b)))) => have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q36)
               (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q37 q8) :); (Tropic.Lin.finish q5
               ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b)))) (Tropic.fork q5 3 (fun h =>
               Scale.R.val (Bundle.vol a)) (Tropic.fork q5 4 (fun h => Scale.R.val (Bundle.vol b)) fun h => Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))) }) false q6 false (Tropic.Pack.spot (Nat.pow 11 1))
               (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot
               (Nat.pow 11 1)))))) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q38) 0 (@Tropic.checked q5 _ _ 11 rfl rfl)
               (Tropic.Step.cmp_z _ _ _ _ q7) :) :); have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q42 := (Tropic.Mag.strong q5
               ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q6) fun h => q6 - (Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b)))) (Tropic.fork q5 3 (fun h =>
               Scale.R.val (Bundle.vol a)) (Tropic.fork q5 4 (fun h => Scale.R.val (Bundle.vol b)) fun h => Scale.R.val (Bundle.vol a) + Scale.R.val (Bundle.vol b))) }) 2 (Scale.v t.h) (q6 - (Scale.R.val (Bundle.vol a) + Scale.R.val
               (Bundle.vol b))) (Tropic.Pack.spot (Nat.pow 11 2)) q37 (Tropic.Step.one q5) (Tropic.Pack.spot (Nat.pow 11 0)) q19 q25 q41 :); have q43 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.weak q5 _ _ q9 q6 _ q23 _ _ q37
               (Classical.byContradiction q40) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 2)) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q23 q7 (Tropic.Step.cmp_z _ _ _ _ q25) _ q43 q44 :);
               (Tropic.Mag.finish _ _ q45 :)
             exact Classical.byContradiction q46)
  upper := by
    obtain ⟨c,hc,u⟩ := h.upper
    obtain ⟨d,hd,v⟩ := k.upper
    refine ⟨c+d, by (set_option backward.isDefEq.respectTransparency false in
                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have q4 := @Scale.instIsStrictOrderedRingR G
                     let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                     let q6 := Tropic.Step.one q5
                     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                     let q10 := Tropic.Step.two q5
                     have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => c + d) (Tropic.fork q5 2 (fun h => d) fun h => c) }) 3 c 7 rfl rfl
                     have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => c + d) (Tropic.fork q5 2 (fun h => d) fun h => c) }) 2 d 7 rfl rfl
                     have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => c + d) (Tropic.fork q5 2 (fun h => d) fun h => c) }) 1 (c + d) 7 rfl rfl
                     have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (Scale.R G) (c + d))
                     have q15 := Tropic.Lin.ofZero _ _ false (c + d) _ (Tropic.Lin.rzNeg _ _ _ q14)
                     have q24 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => c + d) (Tropic.fork q5 2 (fun h => d) fun h => c) }) 0 q6 7 rfl rfl
                     have q27 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => c + d) (Tropic.fork q5 2 (fun h => d) fun h => c) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                     have q29 := fun (q1 : ¬Grow 2 (c + d) 1) => have q19 := (fun (q16 : Tropic.Cmp q5 q10 (c + d) c) => have q17 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q10 q10 c _ q11 q6 _
                       (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) hc (@Tropic.Step.cmp_link q5 q10 _ c q16 (@Tropic.Step.cmp_z q5 q10 _ q6 q1)) (@Tropic.Mag.rootMark q5 q10)) _ (@Tropic.Mag.weak q5 _ q10 q10 _ _ q13 c _ q11 q16
                       (@Tropic.Step.cmp_z q5 q10 _ q6 q1) (@Tropic.Mag.rootMark q5 q10)) :); have q18 := (Tropic.Mag.forceOut _ _ _ q10 _ _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) _ _ q13 q1 q8 _ q17 (@Tropic.checked q5 _ _ 7 rfl rfl) :);
                       (Tropic.Mag.finish _ _ q18 :) :); have q22 := (fun (q9 : ¬Tropic.Cmp q5 q10 (c + d) d) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q19)
                       (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q9) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0
                       (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 q10 (c + d) q6 q1) :) :); have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z q5 q10 (c + d) q6 q1) :);
                       have q25 := (Tropic.Mag.weak _ _ _ q10 _ _ q12 _ _ q24 hd q23 (Tropic.Mag.rootMark q5 q10) :); have q26 := (Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.weak q5 _ q10 q10 _ _ q13 d _ q12 (Classical.byContradiction q22)
                       (Tropic.Step.cmp_z q5 q10 (c + d) q6 q1) (Tropic.Mag.rootMark q5 q10)) :); have q28 := (Tropic.Mag.forceOut _ _ _ q10 _ _ q24 _ _ q13 q1 q8 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                     exact Classical.byContradiction q29), fun U => ?_⟩
    have l := (a.arrow_fst b).push_d U
    have r := (a.arrow_snd b).push_d (U ⊓ (Hom.fst X Y).ker)
    have e : U ⊓ (Hom.fst X Y).ker ⊓ (Hom.snd X Y).ker = ⊥ := by
      refine le_bot_iff.mp ?_
      intro p x hx
      simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_rollIm, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom, El.ext_iff] at hx ⊢
      exact ⟨hx.1.2,hx.2⟩
    rw [e,Bundle.d_bot] at r
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := Bundle.d (Bundle.prod a b) U
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := q3 - (c + d)
     let q7 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q6) (@Scale.R.val G 0)
     let q8 := Scale.R.val q3 - Scale.R.val (c + d)
     let q9 := Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)
     let q10 := Tropic.Step.cost q5 2
     let q11 := Tropic.Step.one q5
     let q12 := U ⊓ Hom.ker (Hom.fst X Y)
     let q13 := Scale.R.val (Bundle.d (Bundle.prod a b) q12)
     let q14 := Bundle.d a (Hom.image (Hom.fst X Y) U)
     let q15 := Bundle.d b (Hom.image (Hom.snd X Y) q12)
     let q16 := Scale.R.val q15
     let q17 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (q14 - c)) (@Scale.R.val G 0)
     let q18 := Scale.R.val q14 - Scale.R.val c
     let q19 := q16 - Scale.R.val d
     let q20 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (q15 - d)) (@Scale.R.val G 0)
     let q21 := @Tropic.Basis.mk q5 (nat_lit 39) (@Tropic.fork q5 (nat_lit 13) (@Tropic.fork q5 (nat_lit 6) (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q7 q8) (Tropic.fork q5 1 (fun h => q8) fun h => q7))
       (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.zero q5) (Tropic.fork q5 5 (fun h => q10) fun h => q11))) (@Tropic.fork q5 (nat_lit 9) (@Tropic.fork q5 (nat_lit 7) (fun h => max
       (Scale.R.val q3 - (q13 + Scale.R.val q14)) 0) (@Tropic.fork q5 (nat_lit 8) (fun h => 2) (fun (x49 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q13
       (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q16)) 0))) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q17) fun h => q18) (Tropic.fork q5 12 (fun h =>
       Tropic.Op.sub q5 q17 q18) fun h => Scale.R.val c)))) (@Tropic.fork q5 (nat_lit 20) (Tropic.fork q5 16 (Tropic.fork q5 14 (fun h => Scale.R.val d) (Tropic.fork q5 15 (fun h => Scale.R.val c + Scale.R.val d) fun h => Scale.R.val q3))
       (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => q13) fun h => Scale.R.val q14) (Tropic.fork q5 19 (fun h => q13 + Scale.R.val q14) fun h => Scale.R.val q3 - (q13 + Scale.R.val q14)))) (@Tropic.fork q5 (nat_lit 24) (@Tropic.fork q5
       (nat_lit 22) (Tropic.fork q5 21 (fun h => Tropic.Op.sub q5 (max (Scale.R.val q3 - (q13 + Scale.R.val q14)) 0) (Scale.R.val q3 - (q13 + Scale.R.val q14))) fun h => q16) (@Tropic.fork q5 (nat_lit 23) (fun (x49 : ℕ) => @HAdd.hAdd
       (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q16) (fun (x49 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q13 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ))
       (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q16)))) (@Tropic.fork q5 (nat_lit 26) (@Tropic.fork q5 (nat_lit 25) (fun (x49 : ℕ) => @Tropic.Op.sub q5 (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El
       (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q13 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q16)) 0) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
       (NSA.Obj.El (fixed ℝ)) _ q13 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q16))) (fun h => q19)) (Tropic.fork q5 27 (fun h => q20) fun h => Tropic.Op.sub q5 q20 q19)))))
     have q22 := Tropic.spot_intro q5 q21 0 (Tropic.Op.sub q5 q7 q8) 39 rfl rfl
     have q23 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q5 q21 1 q8 39 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 q7 39 rfl rfl) (Tropic.Op.subRow q5 q7 q8)
     have q24 := Tropic.spot_intro q5 q21 4 (Tropic.Step.zero q5) 39 rfl rfl
     have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q21 3 q9 39 rfl rfl) _ _ q24 _ _ (Tropic.spot_intro q5 q21 2 q7 39 rfl rfl) (Tropic.Op.subRow q5 q7 (Tropic.Step.zero q5))
     have q26 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzNeg _ _ _ q25)
     have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
     have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q26) (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q24 q27)
     have q30 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 28 _ 39 rfl rfl) q19 _ (Tropic.spot_intro q5 q21 26 q19 39 rfl rfl) q20 _
       (@Tropic.spot_intro q5 q21 27 q20 39 rfl rfl) (@Tropic.Op.subRow q5 q20 q19)))
     have q34 := fun (q32 : Tropic.Cmp q5 2 q11 q20) => Iff.mp (@Iff.refl _) (v (Hom.image (Hom.snd X Y) q12)) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q32)
     have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 13 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 14 _ 39 rfl rfl) _ _
       (@Tropic.spot_intro q5 q21 15 _ 39 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q8 _ (Tropic.spot_intro q5 q21 1 q8 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 15 _ 39 rfl rfl) _ _
       (@Tropic.spot_intro q5 q21 16 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 20 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 19 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 16 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _
       (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 21 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 20 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 7 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q21 q13 _ (@Tropic.spot_intro q5 q21 17 q13 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 18 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 19 _ 39 rfl rfl) rfl) _ q37
     have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 25 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 24 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 9 _ 39 rfl rfl)
       (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzPlus q5 q21 _ (@Tropic.Lin.radd q5 q21 q18 _ (@Tropic.spot_intro q5 q21 11 q18 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 13 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 18 _ 39 rfl rfl)
       (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q21 q19 _ (Tropic.spot_intro q5 q21 26 q19 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 14 _ 39 rfl rfl) q16 _ (@Tropic.spot_intro q5 q21 22 q16 39 rfl rfl)
       (@Tropic.Op.subRow q5 q16 _)))
     have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q21 _ (@Tropic.Lin.radd q5 q21 _ _ q24 q16 _ (@Tropic.spot_intro q5 q21 22 q16 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 23 _ 39 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q21 _ _
       (@Tropic.spot_intro q5 q21 24 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 23 _ 39 rfl rfl) q13 _ (@Tropic.spot_intro q5 q21 17 q13 39 rfl rfl) (@Tropic.Op.subRow q5 q13 _))) _ q39
     have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q36 _ q38) _ q40
     have q42 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
     have q43 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q41) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q24 q42)
     have q53 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 2)) 1))) 39 rfl rfl
     let q56 := Tropic.Step.two q5
     have q59 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl)
     have q60 := Tropic.Mag.ofUnit _ _ (Scale.v t.h) _ (Tropic.Mag.negUnit _ _ _ q59)
     have q64 := fun (q62 : Tropic.Good q5 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q62)
     have q88 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q21 8 2 39 rfl rfl) _ _ (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
     have q89 := Tropic.Lin.ofZero q5 q21 true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 6)) 2))))
       (Tropic.Lin.rzNeg _ _ _ q88)
     have q92 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2)
     have q94 := fun (q87 : ¬Tropic.Cmp q5 q56 2 q11) => have q90 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl) q87 :); have q91 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 6))) q90 2 :); (Tropic.Lin.finish q5 q21 true 2 true (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.spot_intro q5 q21 8 2 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                     (Nat.pow 39 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 6)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))) 2))
                                     (Tropic.Lin.plus _ _ _ _ _ q89 _ q91) 0 (@Tropic.checked q5 q21 _ 39 rfl rfl) q92 :)
     have q97 := fun (q95 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q95)
     have q98 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 8 2 39 rfl rfl) _ _ (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl) (Classical.byContradiction q94) q97 (Tropic.Mag.twoMark q5 (Scale.v t.h))
     have q105 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q21 21 _ 39 rfl rfl) (@Tropic.Op.maxX q5 _ _)
     have q109 := Tropic.Mag.ofUnit _ _ q56 _ (Tropic.Mag.negUnit _ _ _ q59)
     have q115 := fun (q108 : ¬Tropic.Cmp q5 q56 q10 q11) => have q110 := (Tropic.Mag.plus _ _ _ _ q109 _ (@Tropic.Mag.plus q5 q21 q56 _ (@Tropic.Mag.weak q5 q21 q56 q56 q10 _ (Tropic.spot_intro q5 q21 5 q10 39 rfl rfl) _ _
       (Tropic.spot_intro q5 q21 8 2 39 rfl rfl) (@Tropic.Step.cost_ub q5 _ q108) q64 (@Tropic.Mag.rootMark q5 q56)) _ (@Tropic.Mag.weak q5 q21 q56 q56 _ _ (Tropic.spot_intro q5 q21 8 2 39 rfl rfl) q11 _
       (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl) (Classical.byContradiction q94) q97 (@Tropic.Mag.rootMark q5 q56))) :); have q111 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 5 q10 39 rfl rfl) _ q110
       (@Tropic.checked q5 q21 _ 39 rfl rfl) :); have q112 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q21 5 q10 39 rfl rfl) q111 :); have q113 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q56 _ q59) _ q112 :);
       have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl) _ _ (Tropic.spot_intro q5 q21 5 q10 39 rfl rfl) q108 (Tropic.Step.cmp_z _ _ _ _ q34) _ q113 (@Tropic.checked q5 q21 _ 39 rfl rfl) :);
       (Tropic.Mag.finish _ _ q114 :)
     have q116 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 5 q10 39 rfl rfl) _ _ (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl) (Classical.byContradiction q115) q64 (Tropic.Mag.twoMark q5 (Scale.v t.h))
     have q117 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 5 q10 39 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q60 _ q116) (@Tropic.checked q5 q21 _ 39 rfl rfl)
     have q123 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q21 25 _ 39 rfl rfl) (@Tropic.Op.maxX q5 _ _)
     have q126 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 12 _ 39 rfl rfl) q18 _ (Tropic.spot_intro q5 q21 11 q18 39 rfl rfl) q17 _
       (@Tropic.spot_intro q5 q21 10 q17 39 rfl rfl) (@Tropic.Op.subRow q5 q17 q18)))
     have q130 := fun (q128 : Tropic.Cmp q5 2 q11 q17) => Iff.mp (@Iff.refl _) (u (Hom.image (Hom.fst X Y) U)) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q128)
     have q137 := Tropic.Lin.ofGood _ _ true q18 false _ _ (@Tropic.spot_intro q5 q21 12 _ 39 rfl rfl) (Tropic.Op.maxX q5 q18 (Tropic.Step.zero q5))
     have q153 := Tropic.Lin.ofGood _ _ true q19 false _ _ (@Tropic.spot_intro q5 q21 28 _ 39 rfl rfl) (Tropic.Op.maxX q5 q19 (Tropic.Step.zero q5))
     have q169 := fun (q1 : ¬AlmostLE 2 q3 (c + d)) => have q47 := (fun (q46 : ¬Grow 2 1 (max q6 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q48 := (@Iff.mp _ (Tropic.Cmp q5 2 q11 q7) (@RTrop.grow G _ _ _)
       (Classical.byContradiction q47) :); have q49 := (Tropic.Step.cmp_link _ _ _ _ q48 (Tropic.Step.cmp_z _ _ _ _ q34) :); have q55 := (fun (q45 : Tropic.Good q5 false false q9) => have q50 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _
       (Tropic.spot_intro q5 q21 3 q9 39 rfl rfl) q45 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q24 rfl) (Tropic.Pack.spot (Nat.pow 39 3)) q50 :);
       have q52 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q25)) _ q51 :); (Tropic.Lin.finish q5 q21 false q7 false (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q5 q21 2 q7 39 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 3)))) q52 0 q53 q49 :) :); have q76 := (fun (q70 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q8)) => have q71 := (Tropic.Op.maxComp q5 q8 (Tropic.Step.zero q5) q70 :);
       have q72 := (Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q21 3 q9 39 rfl rfl) q71 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q24 rfl)
       (Tropic.Pack.spot (Nat.pow 39 3)) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q25)) _ q73 :); (Tropic.Lin.finish q5 q21 false q7 false (Tropic.Pack.spot (Nat.pow 39 2))
       (Tropic.spot_intro q5 q21 2 q7 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 3)))) q74 0 q53 q49 :) :); have q77 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q22 (Classical.byContradiction q76) :); have q81 := (fun
       (q68 : ¬Tropic.Cmp q5 q56 q7 q8) => have q69 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q21 1 q8 39 rfl rfl) q68 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 1)) q69 (Tropic.Pack.spot
       (Nat.pow 39 0)) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q7 _ (@Tropic.Lin.rzNeg q5 q21 _ q23)) _ q78 :); (Tropic.Lin.finish q5 q21 false q7 false (Tropic.Pack.spot (Nat.pow 39 2))
       (Tropic.spot_intro q5 q21 2 q7 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.spot (Nat.pow 39 0)))) q79 0 (@Tropic.checked q5 q21 _ 39 rfl rfl) q49 :) :); have q82 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q21 2 q7 39 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q8 39 rfl rfl) (Classical.byContradiction q81) q49 (Tropic.Mag.twoMark q5 (Scale.v t.h)) :); have q118 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 q7 39 rfl rfl) q48 (Tropic.Step.cmp_z _ _ _ _ q34) q117 :); have q157 := (fun (q29 : Tropic.Promo q5 true q9 q8) =>
       have q57 := (Tropic.Step.cmp_link _ q56 _ _ (Tropic.Step.promo_cmp _ _ _ _ q29) q55 :); have q103 := (fun (q44 : Tropic.Promo q5 true q8 (max (Scale.R.val q3 - (q13 + Scale.R.val q14)) 0)) =>
       have q58 := (Tropic.Step.cmp_link _ q56 _ _ (@Tropic.Step.promo_cmp q5 q8 _ _ q44) q57 :); have q83 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q21 _ q56 q8 _ (Tropic.spot_intro q5 q21 1 q8 39 rfl rfl) _ _
       (@Tropic.spot_intro q5 q21 7 _ 39 rfl rfl) (@Tropic.Step.promo_cmp q5 q8 _ _ q44) q57 (Tropic.Mag.twoMark q5 (Scale.v t.h))) _ q82 :); have q85 := (fun (q61 : Tropic.Cmp q5 q56 q10 q11) => have q65 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q21 5 q10 39 rfl rfl) _ _ (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl) q61 q64 (Tropic.Mag.twoMark q5 (Scale.v t.h)) :); have q66 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 5 q10 39 rfl rfl) _
       (Tropic.Mag.plus _ _ _ _ q60 _ q65) (@Tropic.checked q5 q21 _ 39 rfl rfl) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 q7 39 rfl rfl) q48
       (Tropic.Step.cmp_z _ _ _ _ q34) q66 :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q21 7 _ 39 rfl rfl) _ _ (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q58 _
       (Tropic.Mag.plus _ _ _ _ q67 _ q83) (@Tropic.checked q5 q21 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :) :); have q86 := (Tropic.Mag.weak _ _ _ q56 _ _ (Tropic.spot_intro q5 q21 5 q10 39 rfl rfl) _ _
       (Tropic.spot_intro q5 q21 8 2 39 rfl rfl) (Tropic.Step.cost_ub _ _ q85) q64 (Tropic.Mag.twoMark q5 (Scale.v t.h)) :); have q99 := (Tropic.Mag.plus _ _ _ _ q60 _ (Tropic.Mag.plus _ _ _ _ q86 _ q98) :);
       have q100 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 5 q10 39 rfl rfl) _ q99 (@Tropic.checked q5 q21 _ 39 rfl rfl) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl) _ _
       (Tropic.spot_intro q5 q21 2 q7 39 rfl rfl) q48 (Tropic.Step.cmp_z _ _ _ _ q34) q100 :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q21 7 _ 39 rfl rfl) _ _ (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl)
       (@Iff.mp _ _ (@Iff.refl _) l) q58 _ (Tropic.Mag.plus _ _ _ _ q101 _ q83) (@Tropic.checked q5 q21 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q102 :) :); have q104 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (@Tropic.spot_intro q5 q21 7 _ 39 rfl rfl) q103 :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) q104 (Tropic.Pack.spot (Nat.pow 39 21)) q105 :); have q121 := (fun
       (q107 : @Tropic.Promo q5 true q8 (@max (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q13 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
       (@Scale.R.val G 0) q16)) 0)) => have q119 := (Tropic.Mag.plus _ _ _ _ q118 _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ q56 q8 _ (Tropic.spot_intro q5 q21 1 q8 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 9 _ 39 rfl rfl)
       (@Tropic.Step.promo_cmp q5 q8 _ _ q107) q57 (Tropic.Mag.twoMark q5 (Scale.v t.h))) _ q82) :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q21 9 _ 39 rfl rfl) _ _ (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl)
       (@Iff.mp _ _ (@Iff.refl _) r) (@Tropic.Step.cmp_link q5 q56 q8 _ (@Tropic.Step.promo_cmp q5 q8 _ _ q107) q57) _ q119 (@Tropic.checked q5 q21 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q120 :) :);
       have q122 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q21 9 _ 39 rfl rfl) q121 :); have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) q122 (Tropic.Pack.spot
       (Nat.pow 39 25)) q123 :); have q140 := (fun (q125 : Tropic.Promo q5 true q8 q18) => have q131 := (Tropic.Step.cmp_link _ q56 _ _ (Tropic.Step.promo_cmp _ _ _ _ q125) q57 :); have q135 := (fun (q127 : Tropic.Promo q5 true q18 q17) =>
       have q132 := (Tropic.Step.cmp_link _ q56 _ _ (Tropic.Step.promo_cmp _ _ _ _ q127) q131 :); have q133 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ _ q11 _
       (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl) q7 _ (Tropic.spot_intro q5 q21 2 q7 39 rfl rfl) q48 (Tropic.Step.cmp_z _ _ _ _ q34) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q21 _ q56 q8 _
       (Tropic.spot_intro q5 q21 1 q8 39 rfl rfl) q18 _ (Tropic.spot_intro q5 q21 11 q18 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q125) q57 (@Tropic.Mag.twoMark q5 _))) _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ q56 q7 _
       (Tropic.spot_intro q5 q21 2 q7 39 rfl rfl) q8 _ (Tropic.spot_intro q5 q21 1 q8 39 rfl rfl) (Classical.byContradiction q81) q49 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q21 _ q56 q18 _
       (Tropic.spot_intro q5 q21 11 q18 39 rfl rfl) q17 _ (Tropic.spot_intro q5 q21 10 q17 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q127) q131 (@Tropic.Mag.twoMark q5 _))) :); have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q21 10 q17 39 rfl rfl) _ _ (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl) q130 q132 _ q133 (@Tropic.checked q5 q21 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q134 :) :);
       have q136 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 10 q17 39 rfl rfl) q135 :); have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))) q136 (Tropic.Pack.spot
       (Nat.pow 39 12)) q137 :); (Tropic.Lin.finish q5 q21 true q18 true (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.spot_intro q5 q21 11 q18 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.spot
       (Nat.pow 39 12)))) (Tropic.Lin.plus _ _ _ _ _ q126 _ q138) 0 (@Tropic.checked q5 q21 _ 39 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q125) :) :); have q141 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q5 q21 11 q18 39 rfl rfl) q140 :); have q146 := (fun (q35 : ¬Tropic.Promo q5 true q8 q19) => have q142 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 26 q19 39 rfl rfl) q35 :);
       have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) q141 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 26))) q142 :); have q144 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q43 _ q106) _ (Tropic.Lin.plus _ _ _ _ _ q124 _ q143) :); (Tropic.Lin.finish q5 q21 true q8 true (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.spot_intro q5 q21 1 q8 39 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 39 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 39 20)) (Tropic.Pack.spot (Nat.pow 39 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 21)) (Tropic.Pack.spot
       (Nat.pow 39 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 22)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 24)) (Tropic.Pack.spot (Nat.pow 39 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 25)) (Tropic.Pack.spot (Nat.pow 39 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 26)) (Tropic.Pack.spot
       (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.spot
       (Nat.pow 39 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.spot (Nat.pow 39 25))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 39 26)))))) q144 0 (@Tropic.checked q5 q21 _ 39 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q29) :) :); have q147 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q146) :); have q151 := (fun
       (q31 : Tropic.Promo q5 true q19 q20) => have q148 := (Tropic.Step.cmp_link _ q56 _ _ (Tropic.Step.promo_cmp _ _ _ _ q31) (Tropic.Step.cmp_link _ q56 _ _ q147 q57) :); have q149 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q21 _ _
       (@Tropic.Mag.weak q5 q21 _ _ q11 _ (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl) q7 _ (Tropic.spot_intro q5 q21 2 q7 39 rfl rfl) q48 (Tropic.Step.cmp_z _ _ _ _ q34) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q21 _ q56 q8 _
       (Tropic.spot_intro q5 q21 1 q8 39 rfl rfl) q19 _ (Tropic.spot_intro q5 q21 26 q19 39 rfl rfl) q147 q57 (@Tropic.Mag.twoMark q5 _))) _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ q56 q7 _
       (Tropic.spot_intro q5 q21 2 q7 39 rfl rfl) q8 _ (Tropic.spot_intro q5 q21 1 q8 39 rfl rfl) (Classical.byContradiction q81) q49 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q21 _ q56 q19 _
       (Tropic.spot_intro q5 q21 26 q19 39 rfl rfl) q20 _ (Tropic.spot_intro q5 q21 27 q20 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q31) (Tropic.Step.cmp_link _ q56 _ _ q147 q57) (@Tropic.Mag.twoMark q5 _))) :);
       have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 27 q20 39 rfl rfl) _ _ (Tropic.spot_intro q5 q21 6 q11 39 rfl rfl) q34 q148 _ q149 (@Tropic.checked q5 q21 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q150 :) :);
       have q152 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 27 q20 39 rfl rfl) q151 :); have q154 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 27))) q152 (Tropic.Pack.spot
       (Nat.pow 39 28)) q153 :); have q155 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q146) :); (Tropic.Lin.finish q5 q21 true q19 true (Tropic.Pack.spot (Nat.pow 39 26)) (Tropic.spot_intro q5 q21 26 q19 39 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 28)) (Tropic.Pack.spot (Nat.pow 39 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 27))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 27))) (Tropic.Pack.spot (Nat.pow 39 28)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q154) 0 (@Tropic.checked q5 q21 _ 39 rfl rfl) q155 :) :); have q158 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q5 q21 1 q8 39 rfl rfl) q157 :); have q159 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q76) :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))) q158
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q22 q159) :); have q167 := (fun (q161 : Tropic.Good q5 true true q9) => have q162 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q5 q8
       (Tropic.Step.zero q5)) q161 :); have q163 := (Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q21 3 q9 39 rfl rfl) q162 :); have q164 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 4))
       (Tropic.Lin.ofGood _ _ false q7 false _ _ q24 rfl) (Tropic.Pack.spot (Nat.pow 39 3)) q163 :); have q165 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q25)) _ q164 :);
       (Tropic.Lin.finish q5 q21 false q7 false (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q5 q21 2 q7 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3))
       (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 3)))) q165 0 q53 q49 :) :);
       (Tropic.Lin.finish q5 q21 true q9 true (Tropic.Pack.spot (Nat.pow 39 3)) (@Tropic.spot_intro _ _ 3 _ 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))))) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))))
          (Tropic.Lin.plus _ _ _ _ _ q28 _ q160) 0 (@Tropic.checked q5 q21 _ 39 rfl rfl) q167 :)
     exact Classical.byContradiction q169)

end OAI.NumberTheory.ShaFiniteness.RC
