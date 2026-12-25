-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth

variable {g : Scale} {f : g.R → g.R}

/-- An interval admits legal parametrization by hyperreals. -/
theorem interval_legal {a b : g.R} (h : a ≤ b) :
    ∃ p : ℝˢ → g.R, Legal p ∧ (∀ x, a ≤ p x ∧ p x ≤ b) ∧
      ∀ y : g.R, a ≤ y → y ≤ b → p y.val = y := by
  let r (x : ℝˢ) := max a.val (min x b.val)
  have hm x : g.Mod (r x) := by (set_option backward.isDefEq.respectTransparency false in
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 let q5 := Tropic.Step.one q4
                                 have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                 let q9 := min x (Scale.R.val b)
                                 let q10 := max (Scale.R.val a) q9
                                 let q11 := Tropic.Op.sub q4 q10 (Scale.R.val a)
                                 let q12 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q10) (Tropic.fork q4 2 (fun h => Scale.R.val b) fun h => q11))
                                                                    (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (Scale.R.val b) q9) fun h => q9) (Tropic.fork q4 6 (fun h => Scale.R.val a) fun h =>
                                   Tropic.Op.sub q4 q10 q9)) }
                                 have q13 := Tropic.spot_intro q4 q12 6 (Scale.R.val a) 15 rfl rfl
                                 have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 3 q11 15 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q4 q12 1 q10 15 rfl rfl) (Tropic.Op.subRow q4 q10 (Scale.R.val a))
                                 have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q12 7 _ 15 rfl rfl) _ _ (Tropic.spot_intro q4 q12 5 q9 15 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q10 15 rfl rfl) (Tropic.Op.subRow q4 q10 q9)
                                 have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                 have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) q9 _ (@Tropic.spot_intro q4 _ 5 q9 15 rfl rfl) _ _
                                   (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ q9))) _ q16
                                 let q20 := Tropic.Step.two q4
                                 have q30 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 6)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                   (Nat.pow 15 1)) 1))) 15 rfl rfl
                                 have q38 := Tropic.spot_intro q4 q12 2 (Scale.R.val b) 15 rfl rfl
                                 have q39 := Tropic.spot_intro q4 q12 4 (Tropic.Op.sub q4 (Scale.R.val b) q9) 15 rfl rfl
                                 have q40 := Tropic.Lin.ofGood _ _ true q11 false _ _ q39 (Tropic.Op.minY q4 x (Scale.R.val b))
                                 have q41 := Tropic.spot_intro q4 q12 7 (Tropic.Op.sub q4 q10 q9) 15 rfl rfl
                                 have q54 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                                 have q56 := fun (q1 : ¬Scale.Mod g (r x)) => have q25 := (fun (q19 : Tropic.Cmp q4 q20 q10 (Scale.R.val a)) => have q21 := (Tropic.Step.cmp_link _ _ _ _ q19 (Tropic.Step.cmp_z q4 (Scale.v g) q10 q5 q1) :);
                                   have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q4 q12 0 q5 15 rfl rfl) (@Scale.R.mod g a) q21 (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q4 q12 1 q10 15 rfl rfl) _ _ q13 q19 (Tropic.Step.cmp_z q4 (Scale.v g) q10 q5 q1) (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (Tropic.spot_intro q4 q12 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q10 15 rfl rfl) q1 q7 _ (Tropic.Mag.plus _ _ _ _ q22 _ q23) (@Tropic.checked q4 q12 _ 15 rfl rfl) :);
                                   (Tropic.Mag.finish _ _ q24 :) :); have q32 := (fun (q26 : ¬Tropic.Cmp q4 q20 q10 q11) => have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q12 3 q11 15 rfl rfl) q26 :);
                                   have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q25) (Tropic.Pack.spot (Nat.pow 15 3)) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _
                                   (@Tropic.Lin.ofZero q4 q12 _ q10 _ (Tropic.Lin.rzNeg _ _ _ q14)) _ q28 :); (Tropic.Lin.finish q4 q12 false q10 false (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q12 1 q10 15 rfl rfl)
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 3)))) q29 0 q30 (Tropic.Step.cmp_z q4 (Scale.v g) q10 q5 q1) :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q32) (Tropic.Step.cmp_z q4 (Scale.v g) q10 q5 q1) :); have q36 := (fun (q18 : Tropic.Promo q4 false q11 (Scale.R.val a)) => have q34 := (Tropic.Step.cmp_link _ q20 _ _
                                   (Tropic.Step.promo_cmp _ _ _ _ q18) q33 :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q4 q12 1 q10 15 rfl rfl) q25 q34 _ (@Tropic.Mag.plus q4 q12 q20 _
                                   (@Tropic.Mag.weak q4 q12 q20 q20 q10 _ (Tropic.spot_intro q4 q12 1 q10 15 rfl rfl) q11 _ (Tropic.spot_intro q4 q12 3 q11 15 rfl rfl) (Classical.byContradiction q32) (Tropic.Step.cmp_z q4
                                   (Scale.v g) q10 q5 q1) (@Tropic.Mag.rootMark q4 q20)) _ (@Tropic.Mag.weak q4 q12 q20 q20 q11 _ (Tropic.spot_intro q4 q12 3 q11 15 rfl rfl) _ _ q13 (Tropic.Step.promo_cmp _ _ _ _ q18) q33
                                   (@Tropic.Mag.rootMark q4 q20))) (@Tropic.checked q4 q12 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q17) (Tropic.Pack.spot
                                   (Nat.pow 15 6)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q13 q36) :); have q42 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q4 (Scale.R.val a) q9 q33) :); have q43 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.spot (Nat.pow 15 4)) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q41 q42) :); have q48 := (fun (q45 : Tropic.Good q4 true true q11) =>
                                   have q46 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q4 (Scale.R.val a) q9) q45 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.cmp_z q4 (Scale.v g) q10 q5 q1) q46 :) :);
                                   have q50 := (fun (q8 : ¬Tropic.Promo q4 true q11 (Scale.R.val b)) => have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))
                                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q8) _ q43 :); (Tropic.Lin.finish q4 q12 true q11 true (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro q4 _ 3 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 6)))
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))))
                                   (Tropic.Lin.plus _ _ _ _ _ q37 _ q44) 0 (@Tropic.checked q4 q12 _ 15 rfl rfl) q48 :) :); have q51 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50) :);
                                   have q52 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q4 q12 0 q5 15 rfl rfl) (@Scale.R.mod g b) (Tropic.Step.cmp_link _ q20 _ _ q51 q33) (Tropic.Mag.rootMark q4 (Scale.v g)) :);
                                   have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q4 q12 _ _ (@Tropic.Mag.weak q4 q12 _ q20 q10 _ (Tropic.spot_intro q4 q12 1 q10 15 rfl rfl) q11 _ (Tropic.spot_intro q4 q12 3 q11 15 rfl rfl)
                                   (Classical.byContradiction q32) (Tropic.Step.cmp_z q4 (Scale.v g) q10 q5 q1) (Tropic.Mag.twoMark q4 (Scale.v g))) _ (@Tropic.Mag.weak q4 q12 _ q20 q11 _
                                   (Tropic.spot_intro q4 q12 3 q11 15 rfl rfl) _ _ q38 q51 q33 (Tropic.Mag.twoMark q4 (Scale.v g)))) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q5 15 rfl rfl) _ _
                                   (Tropic.spot_intro q4 q12 1 q10 15 rfl rfl) q1 q7 _ q53 q54 :); (Tropic.Mag.finish _ _ q55 :)
                                 exact Classical.byContradiction q56)
  refine ⟨(fun x => g.res (r x)), g.legal_res_of_mod (by (set_option backward.isDefEq.respectTransparency false in
                                                          let q5 := fixed ℝ
                                                          have q10 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                          exact fun (q1 : Probe) => have q19 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El q5) (q6 : Plot q4) => have q9 := (fun (q7 : Obj.El q2.obj) =>
                                                            @instMaxHy._proof_1 ℝ Real.instMax (Scale.R.val a) (min (q4 q7) (Scale.R.val b)) :); have q11 := (@legal_auto _ _ _ q10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                            ℝ) q5 Transfer.Prog.empty (Scale.R.val a)) q2 :); have q14 := (fun (q12 : Obj.El q2.obj) => @instMinHy._proof_1 ℝ Real.instMin (q4 q12) (Scale.R.val b) :);
                                                            have q15 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q2 :); have q16 := (@legal_auto _ _ _ (instAllLegalEl q5) (Scale.R.val b) q2 :);
                                                            have q17 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q15 q6) q16 :); have q18 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q11
                                                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 q17) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q18 :) :);
                                                            (@plot_fun q1 (fun i => Obj.El q5) (fun i x => Obj.El q5) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn q5) (fun i x => instLawElInternalSpaceDyn q5)
                                                               (fun i x => max (Scale.R.val a) (min x (Scale.R.val b))) q19 :))) hm, ?_, ?_⟩
  · intro x
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.res g (r x)
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Scale.R.val q2
     let q6 := Tropic.Op.sub q4 q5 (Scale.R.val b)
     let q7 := min x (Scale.R.val b)
     let q8 := max (Scale.R.val a) q7
     let q9 := r x - q5
     let q10 := Tropic.Op.sub q4 (Scale.R.val a) q5
     let q11 := Tropic.Op.sub q4 (Scale.R.val a) (Scale.R.val b)
     let q12 := Tropic.Step.one q4
     let q13 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => Scale.R.val b) fun h => q5)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4
                                        (Scale.R.val b) q7) (Tropic.fork q4 4 (fun h => q7) fun h => Tropic.Op.sub q4 q8 q7))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q8) (Tropic.fork q4 7 (fun h => q9) fun h => q10))
       (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Scale.R.val a) fun h => Tropic.Op.sub q4 q8 (Scale.R.val a)) (Tropic.fork q4 11 (fun h => q11) fun h => q12))) }
     have q14 := Tropic.spot_intro q4 q13 1 (Scale.R.val b) 17 rfl rfl
     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q4 q13 2 q5 17 rfl rfl) (Tropic.Op.subRow q4 q5 (Scale.R.val b))
     have q16 := Tropic.spot_intro q4 q13 3 (Tropic.Op.sub q4 (Scale.R.val b) q7) 17 rfl rfl
     have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q4 q13 4 q7 17 rfl rfl) _ _ q14 (Tropic.Op.subRow q4 (Scale.R.val b) q7)
     have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.rzNeg _ _ _ q17)
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 5 _ 17 rfl rfl) q7 _ (Tropic.spot_intro q4 q13 4 q7 17 rfl rfl) q8 _ (@Tropic.spot_intro q4 q13 6 q8 17 rfl rfl)
       (@Tropic.Op.subRow q4 q8 q7)) _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q9 _ (@Tropic.spot_intro q4 q13 7 q9 17 rfl rfl) q5 _ (Tropic.spot_intro q4 q13 2 q5 17 rfl rfl) q8 _ (@Tropic.spot_intro q4 q13 6 q8 17 rfl rfl)
       (@Tropic.Op.subRow q4 q8 q5)))
     have q20 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
     have q21 := Tropic.Lin.ofGood _ _ true q6 false _ _ q16 (Tropic.Op.minY q4 x (Scale.R.val b))
     have q22 := Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.spot (Nat.pow 17 3)) q21
     let q24 := Tropic.Step.two q4
     have q25 := Tropic.spot_intro q4 q13 9 (Scale.R.val a) 17 rfl rfl
     have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 8 q10 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q5 17 rfl rfl) _ _ q25 (Tropic.Op.subRow q4 (Scale.R.val a) q5)
     have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 10 _ 17 rfl rfl) _ _ q25 q8 _ (@Tropic.spot_intro q4 q13 6 q8 17 rfl rfl) (@Tropic.Op.subRow q4 q8 _)) _ (@Tropic.Lin.rzNeg q4 q13 _
       (@Tropic.Lin.radd q4 q13 q9 _ (@Tropic.spot_intro q4 q13 7 q9 17 rfl rfl) q5 _ (Tropic.spot_intro q4 q13 2 q5 17 rfl rfl) q8 _ (@Tropic.spot_intro q4 q13 6 q8 17 rfl rfl) (@Tropic.Op.subRow q4 q8 q5)))
     have q28 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)
     have q30 := Tropic.Op.impApp _ _ (@Scale.res_approx g (r x)) (hm x)
     have q31 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) q12 q9) (@Iff.refl _) q30
     have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q13 _ q26) _ (@Tropic.Lin.rzPlus q4 q13 _ (Tropic.Lin.rzNeg _ _ _ q15) _ (@Tropic.Lin.radd q4 q13 q11 _ (@Tropic.spot_intro q4 q13 11 q11 17 rfl rfl) _ _ q14 _ _ q25
       (@Tropic.Op.subRow q4 _ _)))
     have q35 := Tropic.Op.leSub q4 (Scale.R.val a) (Scale.R.val b)
     have q36 := @Iff.mp _ (Tropic.Good q4 true true q11) q35 (Iff.mp (@RTrop.le g a b) h)
     have q37 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q13 11 q11 17 rfl rfl) q36
     have q79 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 7 q9 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q5 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 6 q8 17 rfl rfl) (Tropic.Op.subRow q4 q8 q5)
     have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 10 _ 17 rfl rfl) _ _ q25 q8 _ (@Tropic.spot_intro q4 q13 6 q8 17 rfl rfl) (@Tropic.Op.subRow q4 q8 _))) _ q79
     have q81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q13 _ q26) _ q80
     have q87 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q4 q13 10 _ 17 rfl rfl) (Tropic.Op.maxX q4 (Scale.R.val a) q7)
     have q117 := fun (q1 : ¬(a ≤ q2 ∧ q2 ≤ b)) => have q46 := (fun (q32 : Tropic.Good q4 false false q10) => have q34 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q13 8 q10 17 rfl rfl) (Tropic.Step.of_zero _ _ false q32) :);
       have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q33) _ q38 :);
       have q41 := (@Iff.mpr _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4 (Scale.R.val a) q5) (Tropic.Step.of_zero _ _ true q32) :); have q44 := (fun (q40 : Tropic.Good q4 true true q6) => have q42 := (Iff.mpr (@RTrop.le g q2 b)
       (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q5 _) q40) :); (q1 (And.intro (Iff.mpr (@RTrop.le g a q2) q41) q42) :) :); (Tropic.Lin.finish q4 q13 true q6 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q4 q13 0 q6 17 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))))) q39 0
       (@Tropic.checked q4 q13 _ 17 rfl rfl) q44 :) :); have q60 := (fun (q48 : Scale.R.val a = q5) => have q49 := (Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q5) q48) :); have q50 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _
       (Tropic.spot_intro q4 q13 8 q10 17 rfl rfl) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))) q37 :); have q52 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q6 _ q33) _ q51 :); have q54 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q5) q48) :); have q55 := (@Iff.mpr _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4
       (Scale.R.val a) q5) q54 :); have q58 := (fun (q53 : Tropic.Good q4 true true q6) => have q56 := (Iff.mpr (@RTrop.le g q2 b) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q5 _) q53) :); (q1 (And.intro (Iff.mpr (@RTrop.le g a q2) q55) q56) :) :);
       (Tropic.Lin.finish q4 q13 true q6 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
       (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))))) q52 0 (@Tropic.checked q4 q13 _ 17 rfl rfl) q58 :) :); have q61 := (Tropic.Op.impApp _ _ (@Scale.R.gap g a q2) (Iff.mpr
       (Iff.refl (¬Scale.R.val a = q5)) q60) :); have q63 := (fun (q47 : ¬Tropic.Cmp q4 (Scale.v g) q12 q10) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 (Scale.R.val a - q5)) (@Iff.refl _) q61 (@Iff.mpr _ _ (@Iff.refl _) q47) :);
       have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 12 q12 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 8 q10 17 rfl rfl) (Classical.byContradiction q63) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q4
       (Scale.v g)) :); have q67 := (fun (q29 : Tropic.Cmp q4 q24 q10 q9) => have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 8 q10 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 7 q9 17 rfl rfl) q29 q46 (Tropic.Mag.twoMark q4
       (Scale.v g)) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 7 q9 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 12 q12 17 rfl rfl) q31 (Tropic.Step.cmp_link _ _ _ _ q29 q46) _
       (Tropic.Mag.plus _ _ _ _ q64 _ q65) (@Tropic.checked q4 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :); have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 7 q9 17 rfl rfl) q67 :); have q72 := (fun
       (q23 : ¬Tropic.Cmp q4 q24 q10 (Tropic.Op.sub q4 q8 (Scale.R.val a))) => have q69 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q4 q13 10 _ 17 rfl rfl) q23 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 17 10))) q69 (Tropic.Pack.spot (Nat.pow 17 7)) q68 :); (Tropic.Lin.finish q4 q13 false q10 false (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro q4 q13 8 q10 17 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot
       (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q70) 0
       (@Tropic.checked q4 q13 _ 17 rfl rfl) q46 :) :); have q73 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) q46 :); have q74 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q4 (Scale.R.val a) q7 q73) :);
       have q75 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q4 q13 5 _ 17 rfl rfl) q74 :); have q85 := (fun (q82 : Tropic.Promo q4 true q10 q9) => have q83 := (Tropic.Step.cmp_link _ q24 _ _
       (Tropic.Step.promo_cmp _ _ _ _ q82) q46 :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 7 q9 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 12 q12 17 rfl rfl) q31 q83 _ (@Tropic.Mag.plus q4 q13 _ _ q64 _
       (@Tropic.Mag.weak q4 q13 _ q24 q10 _ (Tropic.spot_intro q4 q13 8 q10 17 rfl rfl) q9 _ (Tropic.spot_intro q4 q13 7 q9 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q82) q46 (Tropic.Mag.twoMark q4 (Scale.v g))))
       (@Tropic.checked q4 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :) :); have q86 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 7 q9 17 rfl rfl) q85 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 17 10)) q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q86 :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q81) _ q88 :); have q91 := (fun (q78 : ¬Tropic.Good q4 true true q10) =>
       Tropic.Lin.finish q4 q13 true q10 true (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro q4 q13 8 q10 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot
       (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) q89 0 (@Tropic.checked q4 q13 _ 17 rfl rfl) q78 :); have q92 := (@Iff.mpr _ (Tropic.Good q4 true true q10)
       (Tropic.Op.leSub q4 (Scale.R.val a) q5) (Classical.byContradiction q91) :); have q95 := (fun (q77 : Tropic.Good q4 false false q6) => have q93 := (@Iff.mpr _ (Tropic.Good q4 true true q6) (Tropic.Op.leSub q4 q5 (Scale.R.val b))
       (Tropic.Step.of_zero _ _ true q77) :); have q94 := (And.intro (Iff.mpr (@RTrop.le g a q2) q92) (Iff.mpr (@RTrop.le g q2 b) q93) :); (q1 q94 :) :); have q102 := (fun (q98 : q5 = Scale.R.val b) =>
       have q99 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q5 _) q98) :); have q100 := (@Iff.mpr _ (Tropic.Good q4 true true q6) (Tropic.Op.leSub q4 q5 (Scale.R.val b)) q99 :); have q101 := (And.intro (Iff.mpr
       (@RTrop.le g a q2) q92) (Iff.mpr (@RTrop.le g q2 b) q100) :); (q1 q101 :) :); have q103 := (Tropic.Op.impApp _ _ (@Scale.R.gap g q2 b) (Iff.mpr (Iff.refl (¬q5 = Scale.R.val b)) q102) :); have q105 := (fun (q97 : ¬Tropic.Cmp q4
       (Scale.v g) q12 q6) => @Iff.mp _ (¬¬Grow (Scale.v g) 1 (q5 - Scale.R.val b)) (@Iff.refl _) q103 (@Iff.mpr _ _ (@Iff.refl _) q97) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 12 q12 17 rfl rfl) _ _
       (Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) (Classical.byContradiction q105) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q109 := (fun (q76 : Tropic.Promo q4 false q6 q9) =>
       have q96 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q76) q95 :); have q107 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 7 q9 17 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q76) q95 (Tropic.Mag.twoMark q4 (Scale.v g)) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 7 q9 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 12 q12 17 rfl rfl) q31 q96 _
       (Tropic.Mag.plus _ _ _ _ q106 _ q107) (@Tropic.checked q4 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q108 :) :); have q110 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 7 q9 17 rfl rfl) q109 :);
       have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q75 (Tropic.Pack.spot (Nat.pow 17 7)) q110 :); have q115 := (fun (q112 : Tropic.Good q4 true true q6) => have q113 := (Iff.mpr
       (@RTrop.le g q2 b) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q5 (Scale.R.val b)) q112) :); (q1 (And.intro (Iff.mpr (@RTrop.le g a q2) q92) q113) :) :);
       (Tropic.Lin.finish q4 q13 true q6 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3))
          (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 17 6))))))) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q111) 0
          (@Tropic.checked q4 q13 _ 17 rfl rfl) q115 :)
     exact Classical.byContradiction q117)
  · intro y ya yb
    have e : r y.val = y.val := by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                    let q4 := min (Scale.R.val y) (Scale.R.val b)
                                    let q5 := max (Scale.R.val a) q4
                                    let q6 := Tropic.Op.sub q3 (Scale.R.val y) q4
                                    let q7 := Tropic.Op.sub q3 q5 q4
                                    let q8 := Tropic.Op.sub q3 (Scale.R.val a) (Scale.R.val y)
                                    let q9 := Tropic.Op.sub q3 (Scale.R.val y) (Scale.R.val b)
                                    let q10 := Tropic.Op.sub q3 q5 (Scale.R.val y)
                                    let q11 : (Tropic.Basis q3) := { base := 17, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q4) fun h => Scale.R.val y)) (Tropic.fork q3 3 (fun h =>
                                                                       Tropic.Op.sub q3 q5 (Scale.R.val a)) (Tropic.fork q3 4 (fun h => Scale.R.val a) fun h => q5))) (Tropic.fork q3 8 (Tropic.fork q3 6 (fun h => q7) (Tropic.fork q3 7
                                      (fun h => q8) fun h => Tropic.Op.sub q3 (Scale.R.val b) q4)) (Tropic.fork q3 9 (fun h => Scale.R.val b) (Tropic.fork q3 10 (fun h => q9) fun h => q10))) }
                                    have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 6 q7 17 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q4 17 rfl rfl) _ _ (Tropic.spot_intro q3 q11 5 q5 17 rfl rfl) (Tropic.Op.subRow q3 q5 q4)
                                    have q13 := Tropic.spot_intro q3 q11 2 (Scale.R.val y) 17 rfl rfl
                                    have q14 := Tropic.spot_intro q3 q11 4 (Scale.R.val a) 17 rfl rfl
                                    have q15 := Tropic.Op.subRow q3 (Scale.R.val a) (Scale.R.val y)
                                    have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 7 q8 17 rfl rfl) _ _ q13 _ _ q14 q15
                                    have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q16
                                    have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q4 17 rfl rfl) _ _ q13 (Tropic.Op.subRow q3 (Scale.R.val y) q4)
                                    have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 3 _ 17 rfl rfl) _ _ q14 q5 _ (Tropic.spot_intro q3 q11 5 q5 17 rfl rfl) (@Tropic.Op.subRow q3 q5 _))
                                    have q20 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q17)
                                    have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q11 _ q18) _ (@Tropic.Lin.rzPlus q3 q11 _ (@Tropic.Lin.radd q3 q11 _ _ (@Tropic.spot_intro q3 q11 8 _ 17 rfl rfl) q4 _
                                      (Tropic.spot_intro q3 q11 1 q4 17 rfl rfl) _ _ (@Tropic.spot_intro q3 q11 9 _ 17 rfl rfl) (@Tropic.Op.subRow q3 _ q4)) _ (@Tropic.Lin.radd q3 q11 q9 _ (@Tropic.spot_intro q3 q11 10 q9 17 rfl rfl) _ _
                                      (@Tropic.spot_intro q3 q11 9 _ 17 rfl rfl) _ _ q13 (@Tropic.Op.subRow q3 _ _)))
                                    have q23 := Tropic.Op.leSub q3 (Scale.R.val y) (Scale.R.val b)
                                    have q24 := @Iff.mp _ (Tropic.Good q3 true true q9) q23 (Iff.mp (@RTrop.le g y b) yb)
                                    have q25 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q3 q11 10 q9 17 rfl rfl) q24
                                    have q26 := Tropic.spot_intro q3 q11 8 (Tropic.Op.sub q3 (Scale.R.val b) q4) 17 rfl rfl
                                    have q32 := Tropic.Op.minX q3 (Scale.R.val y) (Scale.R.val b)
                                    have q35 := fun (q21 : ¬Tropic.Good q3 false false q6) => have q27 := (Tropic.Op.minComp q3 (Scale.R.val y) (Scale.R.val b) q21 :); have q28 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q26
                                      (Tropic.Step.of_zero _ _ true q27) :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) q25 :);
                                      have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q22) _ q29 :); have q33 := (fun (q31 : Tropic.Good q3 true true q6) => q21 (Tropic.Step.sign_zero _ _ q32 q31) :);
                                      (Tropic.Lin.finish q3 q11 true q6 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q3 q11 0 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10))
                                         (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 17 10))))) q30 0 (@Tropic.checked q3 q11 _ 17 rfl rfl) q33 :)
                                    have q36 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q35)
                                    have q37 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q11 0 q6 17 rfl rfl) q36
                                    have q38 := Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q37
                                    let q41 := Tropic.Step.two q3
                                    have q42 := Tropic.Lin.rzPlus _ _ _ q12 _ (@Tropic.Lin.rzNeg q3 q11 _ (@Tropic.Lin.radd q3 q11 q10 _ (Tropic.spot_intro q3 q11 11 q10 17 rfl rfl) _ _ q13 q5 _ (Tropic.spot_intro q3 q11 5 q5 17 rfl rfl)
                                      (@Tropic.Op.subRow q3 q5 _)))
                                    have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q11 _ q18) _ q42
                                    have q59 := Tropic.Op.leSub q3 (Scale.R.val a) (Scale.R.val y)
                                    have q60 := @Iff.mp _ (Tropic.Good q3 true true q8) q59 (Iff.mp (@RTrop.le g a y) ya)
                                    have q61 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q11 7 q8 17 rfl rfl) q60
                                    have q68 := fun (q1 : ¬r (Scale.R.val y) = Scale.R.val y) => have q46 := (fun (q45 : Tropic.Good q3 false false q10) => q1 (@Iff.mpr _ _ (@Tropic.Op.eqSub q3 q5 _) q45) :); have q48 := (fun
                                      (q44 : Tropic.Cmp q3 q41 q10 q6) => Tropic.Step.cmp_link _ _ _ _ q44 q46 (Classical.byContradiction q35) :); have q49 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                      (Tropic.spot_intro q3 q11 0 q6 17 rfl rfl) q48 :); have q54 := (fun (q40 : ¬Tropic.Cmp q3 q41 q10 q7) => have q50 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                      (Tropic.spot_intro q3 q11 6 q7 17 rfl rfl) q40 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 0)) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q50 :);
                                      have q52 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q43) _ q51 :); (Tropic.Lin.finish q3 q11 false q10 true (Tropic.Pack.spot (Nat.pow 17 11))
                                      (Tropic.spot_intro q3 q11 11 q10 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
                                      (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 1)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 17 5))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) q52 0 (@Tropic.checked q3 q11 _ 17 rfl rfl) q46 :) :);
                                      have q56 := (fun (q39 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q5 (Scale.R.val a))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q46 (Tropic.Op.maxComp q3
                                      (Scale.R.val a) q4 q39) :); have q57 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q56) :); have q58 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q3 q11 3 _ 17 rfl rfl) q57 :);
                                      have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q61 :); have q66 := (fun
                                      (q63 : Tropic.Good q3 true true q7) => have q64 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q3 (Scale.R.val a) q4) q63 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q46 q64 :) :);
                                      (Tropic.Lin.finish q3 q11 true q7 true (Tropic.Pack.spot (Nat.pow 17 6)) (@Tropic.spot_intro _ _ 6 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot
                                         (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q62) 0 (@Tropic.checked q3 q11 _ 17 rfl rfl) q66 :)
                                    exact Classical.byContradiction q68)
    beta_reduce
    rw [e, Scale.res_val]


/-- A testable mesh, dense modulo all scales. -/
abbrev MeshIndex := HFin horizonN

instance : Nonempty MeshIndex := by
  have h := horizonN_gt 0
  unfold MeshIndex
  (suffices q0 : ∀ (capture : ℕ), 0 < capture → Nonempty (Fin capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q15 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std 0) _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q13 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 horizonN q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :);
        have q12 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.tr_nonempty (HFin horizonN) _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q7))) :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 _ (q8 q10)) :); (Transfer.doneBase q7.stage _ q11 :) :);
        (Transfer.dischargeProof _ _ _ h _ q6 q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
      exact Transfer.doneClose _ _ q15); clear h; intro capture h)
  exact ⟨⟨_,h⟩⟩

def meshWeight (i : MeshIndex) : ℝˢ := hval i / horizonH

set_option maxHeartbeats 4000000 in
theorem meshWeight_bounds (i : MeshIndex) :
    0 ≤ meshWeight i ∧ meshWeight i ≤ 1 := by
  unfold meshWeight horizonH
  (suffices q0 : ∀ (capture : ℕ), ∀ (x3 : Fin capture), @And (@LE.le ℝ _ 0 (Nat.cast x3.val / Nat.cast capture)) (@LE.le ℝ _ (Nat.cast x3.val / Nat.cast capture) 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q8 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast (hval i)) (hnatCast horizonN)
      have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 horizonN q2) => have q25 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage i q5) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _
        (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin horizonN) _ i _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 horizonN i) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (hval i)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval i)) _ (fun i => Nat.cast (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q13 :);
        have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast horizonN) _ q9 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast horizonN) _ (fun i => Nat.cast (q2
        (q4.run i))) q14 q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval i) / hnatCast horizonN) _ (fun i => Nat.cast (q5 i).val / Nat.cast (q2 (q4.run i))) q7
        (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q16) :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval i) / hnatCast horizonN) _
        (fun i => Nat.cast (q5 i).val / Nat.cast (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q19
        (@Transfer.tr_std q4.stage ℝ 1) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => q0 (q2 (q4.run q22)) (q5 q22) :); have q24 := (Transfer.finish _ _
        (Transfer.tr_and _ _ _ _ q18 q21) q23 :); (Transfer.doneBase q4.stage _ q24 :) :); (Transfer.discharge _ _ MeshIndex _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
        (@Transfer.Prog.models_empty q1) q3)) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
      exact Transfer.doneClose _ _ q29); clear i; intro capture i)
  have h : (i.val : ℝ) < _ := Nat.cast_lt.mpr i.isLt
  exact ⟨by positivity, div_le_one_of_le₀ h.le (by positivity)⟩

theorem approx_meshWeight {x : ℝˢ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ i : MeshIndex, |meshWeight i - x| ≤ horizonH⁻¹ := by
  unfold MeshIndex meshWeight horizonH
  have h := horizonN_gt 0
  (suffices q0 : ∀ {x5 : ℝ}, (0 ≤ x5) → (x5 ≤ 1) → ∀ (capture : ℕ), (0 < capture) → @Exists (Fin capture) (fun (i : Fin capture) => @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Nat.cast i.val / Nat.cast capture - x5))
     ((Nat.cast capture)⁻¹)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q29 : (Hy ℝ) := hnatCast horizonN
      have q71 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q69 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :); have q68 := (fun (q8 : Reidx q1)
        (q9 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q8.run i)) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) q10 (@Transfer.tr_std q8.stage ℝ 1) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q67 := (fun (q13 : Reidx q8.stage)
        (q14 : ∀ (i : ShelfModel.Sample), q2 (q8.run (q13.run i)) ≤ 1) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std 0) _ (fun i => 0) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage ℕ 0) :);
        have q65 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q13.stage horizonN q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q15 q17 q16 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q18 :); have q64 := (fun (q20 : Reidx q13.stage) (q21 : ∀ (i : ShelfModel.Sample), 0 < q15 (q20.run i)) => have q58 := (fun (q22 : Obj.El (HFin horizonN)) (q23 : Reidx q20.stage) (q24 : (i : ShelfModel.Sample) → Fin
        (q15 (q20.run (q23.run i)))) (q25 : Rep q23.stage q22 q24) => let q30 := (hnatCast (hval q22) / q29 :); let q31 := (q30 - x :); have q36 := (fun (q26 : ShelfModel.Stage) => have q34 := (fun (q27 : ShelfModel.Sample → ℝ)
        (q28 : Rep q26 q31 q27) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q31 _ q27 (@Transfer.Prog.models_empty q26) q28 :); have q33 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q4 _ q32
        (@Transfer.tr_std q26 Type ℝ) :); (Transfer.doneBase q26 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℝ) q34 :) :); have q37 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast
        (hval q22)) q29 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q15 (q20.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q16 q20) q23) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin horizonN) _ q22 _ q24 q38 q25 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 horizonN q22) _ q39 :); have q41 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (hval q22) _ (fun i => (q24 i).val) (@Transfer.Prog.models_empty q23.stage) q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hval q22)) _ q41 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast (hval q22)) _ (fun i => Nat.cast (q24 i).val) (@Transfer.Prog.models_empty q23.stage) q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast horizonN) _ q38 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q29 _ (fun i => Nat.cast (q15 (q20.run (q23.run i)))) q43 q44 :); have q46 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ q30 _ (fun i => Nat.cast (q24 i).val / Nat.cast (q15 (q20.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q45) :); have q47 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q13) q20) q23 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q2 (q8.run (q13.run (q20.run (q23.run i))))) q46 q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instSubHy._proof_1 ℝ Real.instSub q30 x) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q31 _ (fun i => Nat.cast (q24 i).val / Nat.cast (q15 (q20.run (q23.run i))) - q2 (q8.run (q13.run (q20.run
        (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q50 :); have q52 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q51 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (|q31|) _ (fun i => |Nat.cast (q24 i).val / Nat.cast (q15 (q20.run (q23.run i))) - q2 (q8.run (q13.run (q20.run (q23.run i))))|)
        (@Transfer.Prog.models_empty q23.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q29 _ (fun i => Nat.cast (q15 (q20.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) q44 :);
        have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q29) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q29⁻¹) _ (fun i => (Nat.cast (q15 (q20.run (q23.run i))))⁻¹) q53 q55 :);
        (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q56 :) :); have q59 := (@Transfer.tr_ex q20.stage (HFin horizonN) (fun i => Fin (q15 (q20.run i))) (fun i => |hnatCast (hval i) / q29 - x| ≤ q29⁻¹) (fun i i_1 =>
        |Nat.cast i_1.val / Nat.cast (q15 (q20.run i)) - q2 (q8.run (q13.run (q20.run i)))| ≤ (Nat.cast (q15 (q20.run i)))⁻¹) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ q15 q16 q20))) q58 :); have q62 := (fun (q60 : ShelfModel.Sample) => q0 (q9 (q13.run (q20.run q60))) (q14 (q20.run q60)) _ (q21 q60) :); (Transfer.doneBase q20.stage _
        (Transfer.finish _ _ q59 q62) :) :); (Transfer.dischargeProof _ _ _ h _ q19 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q65 :) :); (Transfer.dischargeProof _ _ _ hx' _ q12 q67 :) :);
        (Transfer.dischargeProof _ _ _ hx _ q7 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q69 :)
      exact Transfer.doneClose _ _ q71); clear x hx hx' h; intro x hx hx' capture h)
  generalize capture = n at *
  rcases hx'.eq_or_lt with e|e
  · subst x
    cases n with
    | zero => exact (lt_irrefl _ h).elim
    | succ k =>
      refine ⟨⟨k,Nat.lt_succ_self k⟩,?_⟩
      simp only [Nat.cast_succ]
      rw [div_sub_one (by positivity : (k : ℝ)+1 ≠ 0)]
      simp [abs_div, abs_of_pos (show 0 < (k : ℝ)+1 by positivity)]
  · have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr h
    have z := Nat.floor_le (mul_nonneg hx hn.le)
    have t := Nat.lt_floor_add_one (x*n)
    have k : x*n < (n : ℝ) := by nlinarith

    refine ⟨⟨_,Nat.cast_lt.mp (z.trans_lt k)⟩,?_⟩
    dsimp
    rw [div_sub' hn.ne', abs_div, abs_of_pos hn, inv_eq_one_div]
    gcongr
    exact abs_le.mpr ⟨by linarith, by linarith⟩

open Scale

def Scale.probeDial (g : Scale) (i : MeshIndex) : g.R :=
  g.res' (meshWeight i) (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := meshWeight i
                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                             let q6 := Tropic.Step.one q5
                             have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                             have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 2 (Tropic.Op.sub q5 q2 q6) 7 rfl rfl
                             have q11 := @Iff.mp (q2 ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q6)) (Tropic.Op.leSub q5 q2 q6) (And.right (meshWeight_bounds i))
                             have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 0 q6 7 rfl rfl
                             have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 1 q2 7 rfl rfl
                             have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                             have q24 := fun (q1 : ¬Mod g q2) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => have q16 := (Tropic.Step.sign_zero q5 q2 (And.left (meshWeight_bounds i)) q15 :); (Tropic.Step.cmp_z q5
                               (v g) q2 q6 q1 q16 :) :); have q19 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                               (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q10 q11) :); have q14 := (Tropic.Lin.plus _ _ _ _ _
                               (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl)
                               (@Tropic.Op.subRow q5 q2 q6))) _ q13 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) true q2 true
                               (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q14 0
                               (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q12 (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (v g) q2 q6 q1) (Tropic.Mag.twoMark q5 (v g)) :);
                               have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q20 q1 q8 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                             exact Classical.byContradiction q24))

set_option maxRecDepth 100000 in
theorem Scale.legal_probeDial : Legal g.probeDial := by unfold probeDial meshWeight; (set_option backward.isDefEq.respectTransparency false in
                                                                                               have q15 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                                                                               have q26 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                               let q27 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q26 }
                                                                                               let q28 := Tropic.Step.one q27
                                                                                               have q30 := fun (q25 : Tropic.Good q27 false false q28) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q25)
                                                                                               let q32 := Tropic.Step.two q27
                                                                                               let q33 := fun (h : ℕ) => q28
                                                                                               have q70 : (∀ (q52 : Obj.El MeshIndex), Mod g (meshWeight q52)) := fun (q52 : Obj.El MeshIndex) => let q54 := (meshWeight q52 :);
                                                                                                 have q56 := (Tropic.spot_intro q27 ({ base := 7, env := Tropic.fork q27 0 q33 (Tropic.fork q27 1 (fun h => q54) fun h =>
                                                                                                 Tropic.Op.sub q27 q54 q28) }) 2 (Tropic.Op.sub q27 q54 q28) 7 rfl rfl :); have q57 := (@Iff.mp (q54 ≤ 1) (Tropic.Good q27 true true
                                                                                                 (Tropic.Op.sub q27 q54 q28)) (Tropic.Op.leSub q27 q54 q28) (And.right (meshWeight_bounds q52)) :); have q58 := (Tropic.spot_intro q27
                                                                                                 ({ base := 7, env := Tropic.fork q27 0 q33 (Tropic.fork q27 1 (fun h => q54) fun h => Tropic.Op.sub q27 q54 q28) }) 0 q28 7 rfl rfl :);
                                                                                                 have q66 := (Tropic.spot_intro q27 ({ base := 7, env := Tropic.fork q27 0 q33 (Tropic.fork q27 1 (fun h => q54) fun h =>
                                                                                                 Tropic.Op.sub q27 q54 q28) }) 1 q54 7 rfl rfl :); have q69 := (fun (q53 : ¬Mod g q54) => have q63 := (fun
                                                                                                 (q61 : Tropic.Good q27 true true q54) => have q62 := (Tropic.Step.sign_zero q27 q54 (And.left (meshWeight_bounds q52)) q61 :);
                                                                                                 (Tropic.Step.cmp_z q27 (v g) q54 q28 q53 q62 :) :); have q65 := (fun (q55 : ¬Tropic.Cmp q27 q32 q54 q28) =>
                                                                                                 have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q58 q55)
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q54 _ _ _ q56 q57) :); have q60 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                 (@Tropic.Lin.ofZero q27 _ _ q54 _ (@Tropic.Lin.radd q27 _ _ _ (@Tropic.spot_intro q27 _ 2 _ 7 rfl rfl) q28 _
                                                                                                 (@Tropic.spot_intro q27 _ 0 q28 7 rfl rfl) q54 _ (@Tropic.spot_intro q27 _ 1 q54 7 rfl rfl) (@Tropic.Op.subRow q27 q54 q28))) _ q59 :);
                                                                                                 (Tropic.Lin.finish q27 ({ base := 7, env := Tropic.fork q27 0 q33 (Tropic.fork q27 1 (fun h => q54) fun h =>
                                                                                                 Tropic.Op.sub q27 q54 q28) }) true q54 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q27 _ 1 q54 7 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 7 2))))) q60 0 (@Tropic.checked q27 _ _ 7 rfl rfl) q63 :) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ q66 _ _ q58
                                                                                                 (Classical.byContradiction q65) (Tropic.Step.cmp_z q27 (v g) q54 q28 q53) (Tropic.Mag.twoMark q27 (v g)) :);
                                                                                                 have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q27 _ 0 q28 7 rfl rfl) _ _
                                                                                                 (@Tropic.spot_intro q27 _ 1 q54 7 rfl rfl) q53 q30 _ q67 (@Tropic.checked q27 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :);
                                                                                                 (Classical.byContradiction q69 :)
                                                                                               exact fun (q1 : Probe) => have q51 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El MeshIndex)
                                                                                                 (q5 : Plot q4) => have q8 := (fun (q6 : Obj.El q2.obj) => @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast (hval
                                                                                                 (q4 q6))) horizonH :); have q9 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q2 :); have q12 := (fun
                                                                                                 (q10 : Obj.El q2.obj) => @hnatCast._proof_1 ℝ Real.instNatCast (hval (q4 q10)) :); have q14 := (fun (q13 : Obj.El q2.obj) =>
                                                                                                 @hval._proof_1 horizonN (q4 q13) :); have q16 := (@legal_auto _ _ _ q15 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                                                 (fixed ℕ) Transfer.Prog.empty horizonN) q2 :); have q17 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q16 q5 :);
                                                                                                 have q18 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q4 i)) q9 (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 q17) :);
                                                                                                 have q19 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hnatCast (hval (q4 i))) q9
                                                                                                 (@Transfer.Prog.plot_read _ _ _ _ _ _ q12 q18) :); have q20 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) horizonH q2 :);
                                                                                                 have q21 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q19 q20) :);
                                                                                                 have q49 : (∀ (q22 : Obj.El q2.obj), Mod g (meshWeight (q4 q22))) := (fun (q22 : Obj.El q2.obj) => let q24 := (meshWeight (q4 q22) :);
                                                                                                 have q34 := (Tropic.spot_intro q27 ({ base := 7, env := Tropic.fork q27 0 q33 (Tropic.fork q27 1 (fun h => q24) fun h =>
                                                                                                 Tropic.Op.sub q27 q24 q28) }) 2 (Tropic.Op.sub q27 q24 q28) 7 rfl rfl :); have q35 := (@Iff.mp (q24 ≤ 1) (Tropic.Good q27 true true
                                                                                                 (Tropic.Op.sub q27 q24 q28)) (Tropic.Op.leSub q27 q24 q28) (And.right (meshWeight_bounds (q4 q22))) :); have q36 := (Tropic.spot_intro q27
                                                                                                 ({ base := 7, env := Tropic.fork q27 0 q33 (Tropic.fork q27 1 (fun h => q24) fun h => Tropic.Op.sub q27 q24 q28) }) 0 q28 7 rfl rfl :);
                                                                                                 have q44 := (Tropic.spot_intro q27 ({ base := 7, env := Tropic.fork q27 0 q33 (Tropic.fork q27 1 (fun h => q24) fun h =>
                                                                                                 Tropic.Op.sub q27 q24 q28) }) 1 q24 7 rfl rfl :); have q46 := (Tropic.checked q27 ({ base := 7, env := Tropic.fork q27 0 q33 (Tropic.fork q27 1
                                                                                                 (fun h => q24) fun h => Tropic.Op.sub q27 q24 q28) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 7 1))))) 7 rfl rfl :); have q48 := (fun (q23 : ¬Mod g q24) => have q41 := (fun (q39 : Tropic.Good q27 true true q24) =>
                                                                                                 have q40 := (Tropic.Step.sign_zero q27 q24 (And.left (meshWeight_bounds (q4 q22))) q39 :); (Tropic.Step.cmp_z q27 (v g) q24 q28 q23 q40 :) :);
                                                                                                 have q43 := (fun (q31 : ¬Tropic.Cmp q27 q32 q24 q28) => have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q36 q31) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                                                 (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q34 q35) :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q27 _ _ q24 _
                                                                                                 (@Tropic.Lin.radd q27 _ _ _ (@Tropic.spot_intro q27 _ 2 _ 7 rfl rfl) q28 _ (@Tropic.spot_intro q27 _ 0 q28 7 rfl rfl) q24 _
                                                                                                 (@Tropic.spot_intro q27 _ 1 q24 7 rfl rfl) (@Tropic.Op.subRow q27 q24 q28))) _ q37 :); (Tropic.Lin.finish q27
                                                                                                 ({ base := 7, env := Tropic.fork q27 0 q33 (Tropic.fork q27 1 (fun h => q24) fun h => Tropic.Op.sub q27 q24 q28) }) true q24 true
                                                                                                 (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q27 _ 1 q24 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q38 0
                                                                                                 (@Tropic.checked q27 _ _ 7 rfl rfl) q41 :) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ q36 (Classical.byContradiction q43)
                                                                                                 (Tropic.Step.cmp_z q27 (v g) q24 q28 q23) (Tropic.Mag.twoMark q27 (v g)) :);
                                                                                                 have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q44 q23 q30 _ q45 q46 :); (Tropic.Mag.finish _ _ q47 :) :);
                                                                                                 (Classical.byContradiction q48 :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_res' g q2) q21) q49 (@plot_proof q2 _ q49) :) :);
                                                                                                 (@plot_fun q1 (fun i => Obj.El MeshIndex) (fun i x => R g) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i =>
                                                                                                    instLawElInternalSpaceDyn MeshIndex) (fun i x => instLawRWitnessInternalSpaceDyn g) (fun i i_1 => res' g (hnatCast (hval i_1) / horizonH)
                                                                                                    (q70 i_1)) q51 :))

theorem Scale.probeDial_bounds (i : MeshIndex) : 0 ≤ g.probeDial i ∧ g.probeDial i ≤ 1 := by
  unfold probeDial res'
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := meshWeight i
   let q3 := res g q2
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q10 := fun (q8 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
   let q12 := Tropic.Step.two q6
   let q13 := R.val q3
   let q14 := q2 - q13
   let q15 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@R.val g 0) q13
   let q16 := Tropic.Op.sub q6 q13 q7
   let q17 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q14) fun h => q7) (Tropic.fork q6 2 (fun h => q15) fun h => q13)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h =>
     Tropic.Op.sub q6 q2 q7) fun h => q2) (Tropic.fork q6 6 (fun h => q16) fun h => Tropic.Step.zero q6)) }
   have q18 := Tropic.spot_intro q6 q17 4 (Tropic.Op.sub q6 q2 q7) 13 rfl rfl
   have q19 := @Iff.mp (q2 ≤ 1) (Tropic.Good q6 true true (Tropic.Op.sub q6 q2 q7)) (Tropic.Op.leSub q6 q2 q7) (And.right (meshWeight_bounds i))
   have q30 := fun (q4 : ¬Tropic.Cmp q6 (v g) q2 q7) => have q25 := (fun (q23 : Tropic.Good q6 true true q2) => have q24 := (Tropic.Step.sign_zero q6 q2 (And.left (meshWeight_bounds i)) q23 :); (Tropic.Step.cmp_z _ _ _ _ q4 q24 :) :);
     have q27 := (fun (q11 : ¬Tropic.Cmp q6 q12 q2 q7) => have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q11 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 1))) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q18 q19) :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q2 _ (@Tropic.Lin.radd q6 _ _ _
     (@Tropic.spot_intro q6 _ 4 _ 13 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 1 q7 13 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 5 q2 13 rfl rfl) (@Tropic.Op.subRow q6 q2 q7))) _ q21 :); (Tropic.Lin.finish q6 q17 true q2 true (Tropic.Pack.spot
     (Nat.pow 13 5)) (@Tropic.spot_intro q6 _ 5 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q22 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q25 :) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q4) (Tropic.Mag.twoMark q6 (v g)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 1 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 q2 13 rfl rfl) q4 q10 _ q28 (@Tropic.checked q6 q17 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :)
   have q31 := Tropic.Op.impApp _ _ (@res_approx g q2) (Classical.byContradiction q30)
   have q32 := @Iff.mp _ (¬Tropic.Cmp q6 (v g) q7 q14) (@Iff.refl _) q31
   have q34 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl) (And.left (meshWeight_bounds i))
   have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q17 _ _ q18 q7 _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl) (@Tropic.Op.subRow q6 q2 q7)) _ (@Tropic.Lin.rzNeg q6 q17 _
     (@Tropic.Lin.radd q6 q17 q14 _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl) (@Tropic.Op.subRow q6 q2 q13)))
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _ (Tropic.spot_intro q6 q17 6 q16 13 rfl rfl) q7 _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl)
     (@Tropic.Op.subRow q6 q13 q7))) _ q40
   have q82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _ (Tropic.spot_intro q6 q17 6 q16 13 rfl rfl) q7 _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl)
     (@Tropic.Op.subRow q6 q13 q7))) _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q14 _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl)
     (@Tropic.Op.subRow q6 q2 q13)))
   have q102 := fun (q39 : ¬Tropic.Good q6 true true q16) => have q62 := (fun (q60 : ¬Tropic.Promo q6 false q16 q14) => Tropic.Lin.finish q6 q17 true q16 true (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro q6 q17 6 q16 13 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot (Nat.pow 13 0))))
     (@Tropic.Lin.plus q6 q17 _ q16 _ (Tropic.Lin.ofZero _ _ true q16 _ q41) _ (@Tropic.Lin.plus q6 q17 _ q16 _ (@Tropic.Lin.ofGood q6 q17 _ q16 _ _ _ q18 q19) _ (@Tropic.Lin.ofNotPromo q6 q17 q16 _ q14 _
     (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q60))) 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q39 :); have q63 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62) :); have q65 := (fun
     (q64 : Tropic.Good q6 false false q16) => q39 (Tropic.Step.of_zero _ _ true q64) :); have q69 := (fun (q67 : @Eq (Obj.El (fixed ℝ)) q13 (@R.val g 1)) => have q68 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
     (@Tropic.Op.eqSub q6 q13 q7) q67) :); (q39 q68 :) :); have q70 := (Tropic.Op.impApp _ _ (@R.gap g q3 1) (Iff.mpr (@Iff.refl _) q69) :); have q72 := (fun (q66 : ¬Tropic.Cmp q6 (v g) q7 q16) => @Iff.mp _ (@Not (@Not (@Grow (Obj.El
     (fixed ℝ)) _ _ (v g) 1 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q13 (@R.val g 1))))) (@Iff.refl _) q70 (@Iff.mpr _ _ (@Iff.refl _) q66) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 q16 13 rfl rfl) (Classical.byContradiction q72) q10 (Tropic.Mag.rootMark q6 (v g)) :); have q74 := (Tropic.Mag.weak _ _ _ q12 _ _
     (Tropic.spot_intro q6 q17 6 q16 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q63 q65 (Tropic.Mag.twoMark q6 (v g)) :); have q76 := (fun (q44 : ¬Tropic.Good q6 false false q2) => have q52 := (fun
     (q50 : Tropic.Good q6 true true q2) => have q51 := (Tropic.Step.sign_zero q6 q2 (And.left (meshWeight_bounds i)) q50 :); (q44 q51 :) :); have q54 := (fun (q46 : ¬Tropic.Cmp q6 q12 q2 q7) =>
     have q47 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) q47 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 4))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q18 q19) :); have q49 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q2 _ (@Tropic.Lin.radd q6 q17 _ _ q18 q7 _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q2 _
     (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl) (@Tropic.Op.subRow q6 q2 q7))) _ q48 :); (Tropic.Lin.finish q6 q17 true q2 true (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 4))))) q49 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q52 :) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl)
     (Classical.byContradiction q54) q44 (Tropic.Mag.twoMark q6 (v g)) :); have q57 := (fun (q45 : ¬Tropic.Cmp q6 (v g) q2 q7) => have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) _ _
     (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl) q45 q10 _ q55 (@Tropic.checked q6 q17 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q56 :) :); have q58 := (Tropic.Op.impApp _ _ (@res_approx g q2) (Classical.byContradiction q57) :);
     have q59 := (@Iff.mp _ (¬Tropic.Cmp q6 (v g) q7 q14) (@Iff.refl _) q58 :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q59
     (Tropic.Step.cmp_link _ q12 _ _ q63 q65) _ (Tropic.Mag.plus _ _ _ _ q73 _ q74) (@Tropic.checked q6 q17 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :); have q78 := (fun (q43 : ¬Tropic.Cmp q6 (v g) q2 q7) =>
     Tropic.Step.cmp_z _ _ _ _ q43 (Classical.byContradiction q76) :); have q79 := (Tropic.Op.impApp _ _ (@res_approx g q2) (Classical.byContradiction q78) :); have q80 := (@Iff.mp _ (¬Tropic.Cmp q6 (v g) q7 q14) (@Iff.refl _) q79 :);
     have q84 := (fun (q83 : ¬Tropic.Good q6 true false q16) => q39 (Tropic.Step.sign_cover _ _ q83) :); have q85 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q17 6 q16 13 rfl rfl) (Classical.byContradiction q84) :);
     have q86 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q82) (Tropic.Pack.spot (Nat.pow 13 6)) q85 :); have q89 := (fun (q87 : Tropic.Cmp q6 q12 q7 q2) => Tropic.Step.cmp_link _ _ _ _ q87 q10
     (Classical.byContradiction q76) :); have q90 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl) q89 :); have q94 := (fun (q81 : ¬Tropic.Promo q6 false q7 q14) =>
     have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q81 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q90 (Tropic.Pack.spot (Nat.pow 13 0)) q91 :);
     (Tropic.Lin.finish q6 q17 true q7 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
     (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))))) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0))))
     (Tropic.Lin.plus _ _ _ _ _ q86 _ q92) 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) (Tropic.Step.pos_one q6) :) :); have q95 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q94) :); have q97 := (fun
     (q42 : Tropic.Promo q6 false q16 q14) => have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q80 (Tropic.Step.cmp_link _ q12 _ _ q95 q10) _
     (@Tropic.Mag.plus q6 q17 _ _ q73 _ (@Tropic.Mag.weak q6 q17 _ q12 q16 _ (Tropic.spot_intro q6 q17 6 q16 13 rfl rfl) q14 _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) (@Tropic.Step.promo_cmp q6 q16 q14 _ q42) q65 (Tropic.Mag.twoMark q6
     (v g)))) (@Tropic.checked q6 q17 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :) :); have q98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q97 :); have q99 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (@Tropic.Lin.ofGood q6 q17 _ q16 _ _ _ q18 q19) (Tropic.Pack.spot (Nat.pow 13 0)) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q41) _ q99 :);
     (Tropic.Lin.finish q6 q17 true q16 true (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro q6 q17 6 q16 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 13 5))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.spot (Nat.pow 13 0)))) q100 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q39 :)
   have q103 := @Iff.mpr (@LE.le (Obj.El (fixed ℝ)) _ q13 (@R.val g 1)) (Tropic.Good q6 true true q16) (Tropic.Op.leSub q6 q13 q7) (Classical.byContradiction q102)
   have q126 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q15 _ (Tropic.spot_intro q6 q17 2 q15 13 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) _ _
     (@Tropic.spot_intro q6 q17 7 _ 13 rfl rfl) (@Tropic.Op.subRow q6 _ q13)))
   have q127 := Tropic.spot_intro q6 q17 7 (Tropic.Step.zero q6) 13 rfl rfl
   have q128 := Tropic.Lin.ofGood _ _ false q15 true _ _ q127 rfl
   have q136 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
   have q138 := fun (q1 : ¬(0 ≤ q3 ∧ q3 ≤ 1)) => have q106 := (fun (q38 : Tropic.Good q6 true false q13) => have q104 := (@Iff.mpr _ (Tropic.Good q6 true false q13) (@RTrop.le g 0 q3) q38 :); (q1 (And.intro q104 (Iff.mpr
     (@RTrop.le g q3 1) q103)) :) :); have q108 := (fun (q33 : ¬Tropic.Promo q6 true q13 q14) => have q35 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q33 :); have q36 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 13 5)) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q13 _ (@Tropic.Lin.radd q6 q17 q14 _
     (@Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 5 q2 13 rfl rfl) (@Tropic.Op.subRow q6 q2 q13))) _ q36 :); (Tropic.Lin.finish q6 q17 true q13 false
     (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q37 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q106 :) :);
     have q109 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q108) :); have q113 := (fun (q110 : Tropic.Good q6 false false q13) => have q111 := (@Iff.mpr _ (Tropic.Good q6 true false q13) (@RTrop.le g 0 q3)
     (Tropic.Step.of_zero q6 q13 false q110) :); (q1 (And.intro q111 (Iff.mpr (@RTrop.le g q3 1) q103)) :) :); have q119 := (fun (q115 : @Eq (Obj.El (fixed ℝ)) (@R.val g 0) q13) => have q116 := (Tropic.Step.of_zero q6 q13 false (@Iff.mp _ _
     (@Tropic.Op.eqZero q6 q13) q115) :); have q117 := (@Iff.mpr _ (Tropic.Good q6 true false q13) (@RTrop.le g 0 q3) q116 :); (q1 (And.intro q117 (Iff.mpr (@RTrop.le g q3 1) q103)) :) :); have q120 := (Tropic.Op.impApp _ _ (@R.gap g 0 q3)
     (Iff.mpr (@Iff.refl _) q119) :); have q122 := (fun (q114 : ¬Tropic.Cmp q6 (v g) q7 q15) => @Iff.mp _ (¬¬Grow (v g) 1 q15) (@Iff.refl _) q120 (@Iff.mpr _ _ (@Iff.refl _) q114) :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q15 13 rfl rfl) (Classical.byContradiction q122) q10 (Tropic.Mag.rootMark q6 (v g)) :); have q124 := (Tropic.Mag.weak _ _ _ q12 _ _
     (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) q109 q113 (Tropic.Mag.twoMark q6 (v g)) :); have q131 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q122) q10 :);
     have q133 := (fun (q125 : ¬Tropic.Cmp q6 q12 q15 q13) => have q129 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) q125 :); have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 7))) q128 (Tropic.Pack.spot (Nat.pow 13 3)) q129 :); (Tropic.Lin.finish q6 q17 false q15 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q17 2 q15 13 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 7))) (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Lin.plus _ _ _ _ _ q126 _ q130) 0 (@Tropic.checked q6 q17 _ 13 rfl rfl) q131 :) :); have q134 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 2 q15 13 rfl rfl) _ _
     (Tropic.spot_intro q6 q17 3 q13 13 rfl rfl) (Classical.byContradiction q133) q131 (Tropic.Mag.twoMark q6 (v g)) :); have q135 := (Tropic.Mag.plus _ _ _ _ q123 _ (Tropic.Mag.plus _ _ _ _ q124 _ q134) :);
     have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q14 13 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 13 rfl rfl) q32 (Tropic.Step.cmp_link _ q12 _ _ q109 q113) _ q135 q136 :); (Tropic.Mag.finish _ _ q137 :)
   exact Classical.byContradiction q138)

theorem Scale.probeDial_surject {x : g.R} (hp : 0 ≤ x) (hq : x ≤ 1) : ∃ i, g.probeDial i = x := by
  obtain ⟨i,h⟩ := approx_meshWeight (x := x.val) (by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := fun (q1 : ¬0 ≤ R.val x) => q1 (@Iff.mp _ _ (@RTrop.le g _ x) hp)
                                                      exact Classical.byContradiction q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                let q4 := Tropic.Step.one q3
                                                                                                have q5 := @Iff.mpr (R.val x ≤ 1) (Tropic.Good q3 true true (Tropic.Op.sub q3 (R.val x) q4)) (Tropic.Op.leSub q3 (R.val x) q4) (@Iff.mp _ _
                                                                                                  (Tropic.Op.leSub q3 (R.val x) q4) (@Iff.mp _ _ (@RTrop.le g x _) hq))
                                                                                                exact Classical.byContradiction (fun (q1 : ¬R.val x ≤ 1) => q1 q5)))
  exact ⟨i,res_eq (by (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                       let q4 := meshWeight i - R.val x
                       let q5 := Tropic.Op.sub q3 |meshWeight i - R.val x| (Tropic.Op.neg q3 q4)
                       let q6 := horizonH⁻¹
                       let q7 := Tropic.Op.sub q3 |meshWeight i - R.val x| q6
                       let q8 := Tropic.Step.one q3
                       let q9 : (Tropic.Basis q3) := { base := 23, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.neg q3 q4) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) (Tropic.fork q3 3
                                                         (fun h => Tropic.Op.sub q3 |meshWeight i - R.val x| q4) fun h => |meshWeight i - R.val x|))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => q5) fun h => q7) (Tropic.fork q3 7 (fun h =>
                         q6) (Tropic.fork q3 8 (fun h => q8) fun h => horizonH))) }
                       have q10 := Tropic.spot_intro q3 q9 0 (Tropic.Op.neg q3 q4) 23 rfl rfl
                       have q11 := Tropic.spot_intro q3 q9 2 (Tropic.Step.zero q3) 23 rfl rfl
                       have q12 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q3 q9 1 q4 23 rfl rfl) _ _ q11 (Tropic.Op.negRow q3 q4)
                       have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 q9 _ _ (@Tropic.spot_intro q3 q9 3 _ 23 rfl rfl) q4 _ (Tropic.spot_intro q3 q9 1 q4 23 rfl rfl) _ _ (@Tropic.spot_intro q3 q9 4 _ 23 rfl rfl)
                         (@Tropic.Op.subRow q3 _ q4))
                       have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q9 _ (@Tropic.Lin.radd q3 q9 q5 _ (@Tropic.spot_intro q3 q9 5 q5 23 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro q3 q9 4 _ 23 rfl rfl)
                         (@Tropic.Op.subRow q3 _ _))) _ (@Tropic.Lin.rzTimes q3 q9 _ (@Tropic.Lin.radd q3 q9 q7 _ (@Tropic.spot_intro q3 q9 6 q7 23 rfl rfl) q6 _ (@Tropic.spot_intro q3 q9 7 q6 23 rfl rfl) _ _
                         (@Tropic.spot_intro q3 q9 4 _ 23 rfl rfl) (@Tropic.Op.subRow q3 _ q6)) 2)
                       have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13) _ q14
                       have q16 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
                       have q17 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q15) (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q11 q16)
                       have q18 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q3 q9 5 q5 23 rfl rfl) (@Tropic.Op.maxY q3 q4 _)
                       let q20 := Tropic.Step.two q3
                       have q23 := fun (q21 : Tropic.Good q3 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q21)
                       have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q9 8 q8 23 rfl rfl)
                       have q25 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (v g) _ q24) 2
                       have q30 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) horizonH
                       have q31 := Tropic.Step.inv_good q3 horizonH q6 rfl true true
                       have q32 := Tropic.Step.inv_good q3 horizonH q6 rfl false false
                       have q35 := fun (q29 : Tropic.Good q3 false false horizonH) => have q33 := (Iff.mp q31 (Tropic.Step.of_zero q3 q6 true (Iff.mpr q32 q29)) :);
                         (@Iff.mp (0 < horizonH) (¬Tropic.Good q3 true true horizonH) q30 (And.left horizon_inf) q33 :)
                       have q36 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q3 q9 9 horizonH 23 rfl rfl) _ _ (Tropic.spot_intro q3 q9 7 q6 23 rfl rfl) rfl q35
                       have q37 := Tropic.Mag.ofUnit _ _ (v g) _ (Tropic.Mag.negUnit _ _ _ q36)
                       have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q9 q5 _ (Tropic.spot_intro q3 q9 5 q5 23 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro q3 q9 4 _ 23 rfl rfl) (@Tropic.Op.subRow q3 _ _)) _ (@Tropic.Lin.rzNeg q3 q9 _
                         (@Tropic.Lin.radd q3 q9 q7 _ (Tropic.spot_intro q3 q9 6 q7 23 rfl rfl) q6 _ (Tropic.spot_intro q3 q9 7 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q3 q9 4 _ 23 rfl rfl) (@Tropic.Op.subRow q3 _ q6)))
                       have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q9 _ q12) _ q39
                       have q41 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q4 _ q40) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Lin.ofGood _ _ false q4 true _ _ q11 rfl)
                       have q48 := @Iff.mp _ (Tropic.Good q3 true true q7) (Tropic.Op.leSub q3 (|meshWeight i - R.val x|) q6) h
                       have q49 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q3 q9 6 q7 23 rfl rfl) q48
                       have q50 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q49 2
                       have q51 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q3 q9 3 _ 23 rfl rfl) (@Tropic.Op.maxX q3 q4 _)
                       have q53 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q9 _ q5 _ q15) (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q11 q16)
                       have q84 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q3 q9 3 _ 23 rfl rfl) (@Tropic.Op.maxX q3 q4 _)
                       have q90 := fun (q1 : ¬AlmostEq (v g) (meshWeight i) (R.val x)) => have q27 := (fun (q26 : ¬Tropic.Cmp q3 (v g) q8 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _
                         (Tropic.spot_intro q3 q9 8 q8 23 rfl rfl) _ _ (Tropic.spot_intro q3 q9 1 q4 23 rfl rfl) (Classical.byContradiction q27) q23 (Tropic.Mag.rootMark q3 (v g)) :); have q43 := (Tropic.Step.cmp_link _ _ _ _
                         (Classical.byContradiction q27) q23 :); have q63 := (fun (q42 : Tropic.Cmp q3 q20 q4 q5) => have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q9 1 q4 23 rfl rfl) _ _
                         (Tropic.spot_intro q3 q9 5 q5 23 rfl rfl) q42 q43 (Tropic.Mag.twoMark q3 (v g)) :); have q56 := (fun (q54 : Tropic.Good q3 true true q5) => have q55 := (Tropic.Step.sign_zero _ q5 (@Tropic.Op.maxY q3 q4 _) q54 :);
                         (Tropic.Step.cmp_link _ _ _ _ q42 q43 q55 :) :); have q58 := (fun (q45 : ¬Tropic.Cmp q3 q20 q5 q6) => have q46 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q9 7 q6 23 rfl rfl) q45 :);
                         have q47 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q46 2 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q51 _
                         (Tropic.Lin.plus _ _ _ _ _ q47 _ q50) :); (Tropic.Lin.finish q3 q9 true q5 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q3 q9 5 q5 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6))
                         (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) 2))) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.plus
                         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q52) 0
                         (@Tropic.checked q3 q9 _ 23 rfl rfl) q56 :) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q9 5 q5 23 rfl rfl) _ _ (Tropic.spot_intro q3 q9 7 q6 23 rfl rfl) (Classical.byContradiction q58)
                         (Tropic.Step.cmp_link _ _ _ _ q42 q43) (Tropic.Mag.twoMark q3 (v g)) :); have q60 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q44 _ q59) :); have q61 := (Tropic.Mag.plus _ _ _ _
                         (Tropic.Mag.plus _ _ _ _ q25 _ q28) _ q60 :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q9 8 q8 23 rfl rfl) _ _ (Tropic.spot_intro q3 q9 9 horizonH 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                         (@below g)) q23 _ q61 (@Tropic.checked q3 q9 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :); have q64 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q9 5 q5 23 rfl rfl) q63 :);
                         have q67 := (fun (q65 : Tropic.Cmp q3 q20 q4 q6) => have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q9 8 q8 23 rfl rfl) _ _ (Tropic.spot_intro q3 q9 9 horizonH 23 rfl rfl) (@Iff.mp _ _
                         (@Iff.refl _) (@below g)) q23 _ (@Tropic.Mag.plus q3 q9 _ _ (Tropic.Mag.plus _ _ _ _ q25 _ q28) _ (@Tropic.Mag.plus q3 q9 _ _ q37 _ (@Tropic.Mag.weak q3 q9 _ q20 q4 _ (Tropic.spot_intro q3 q9 1 q4 23 rfl rfl) q6 _
                         (Tropic.spot_intro q3 q9 7 q6 23 rfl rfl) q65 q43 (Tropic.Mag.twoMark q3 (v g))))) (@Tropic.checked q3 q9 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :); have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                         (Tropic.spot_intro q3 q9 7 q6 23 rfl rfl) q67 :); have q73 := (fun (q38 : ¬Tropic.Cmp q3 q20 q4 q7) => have q69 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q9 6 q7 23 rfl rfl) q38 :);
                         have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q68 (Tropic.Pack.spot (Nat.pow 23 6)) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 23 5))) q64 _ q70 :); (Tropic.Lin.finish q3 q9 false q4 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q3 q9 1 q4 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q71) 0 (@Tropic.checked q3 q9 _ 23 rfl rfl) q43 :) :);
                         have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q9 1 q4 23 rfl rfl) _ _ (Tropic.spot_intro q3 q9 6 q7 23 rfl rfl) (Classical.byContradiction q73) q43 (Tropic.Mag.twoMark q3 (v g)) :);
                         have q75 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) q43 :); have q80 := (fun (q19 : Tropic.Cmp q3 q20 q7 q6) => have q76 := (Tropic.Mag.weak _ _ _ _ _ _
                         (Tropic.spot_intro q3 q9 6 q7 23 rfl rfl) _ _ (Tropic.spot_intro q3 q9 7 q6 23 rfl rfl) q19 q75 (Tropic.Mag.twoMark q3 (v g)) :); have q77 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q74 _ q76) :);
                         have q78 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q25 _ q28) _ q77 :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q9 8 q8 23 rfl rfl) _ _
                         (Tropic.spot_intro q3 q9 9 horizonH 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@below g)) q23 _ q78 (@Tropic.checked q3 q9 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :);
                         have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q9 7 q6 23 rfl rfl) q80 :); have q82 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q81 2 :);
                         have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 5)) q18 _ q82 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q84 _ q83 :); have q88 := (fun
                         (q86 : Tropic.Good q3 true false q7) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) q43 (Tropic.Step.sign_zero _ _ q86 q48) :);
                         (Tropic.Lin.finish q3 q9 true q7 false (Tropic.Pack.spot (Nat.pow 23 6)) (@Tropic.spot_intro _ _ 6 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5))
                            (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot
                            (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) 2))) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 23 5)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q85) 1 (@Tropic.checked q3 q9 _ 23 rfl rfl) q88 :)
                       exact Classical.byContradiction q90))⟩

def Scale.probeMesh (a b : g.R) (i : MeshIndex) : g.R := a + g.probeDial i * (b-a)

theorem Scale.legal_probeMesh : Legal (@Scale.probeMesh g) := by unfold Scale.probeMesh; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (legal_add J_2) (Plot.app
                                                                   (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_mul J_2) (Plot.app
  (legal_probeDial J_2) ‹Plot x_2›)) (Plot.app (Plot.app (legal_sub J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
  (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))

theorem Scale.probeMesh_bounds {a b : g.R} (h : a ≤ b) (i : MeshIndex) :
    a ≤ probeMesh a b i ∧ probeMesh a b i ≤ b := by
  obtain ⟨l,u⟩ := g.probeDial_bounds i
  unfold probeMesh
  constructor <;> nlinarith

theorem Scale.probeMesh_surject {a x b : g.R} (l : a ≤ x) (u : x ≤ b) :
    ∃ i, probeMesh a b i = x := by

  rcases (l.trans u).eq_or_lt with e|e
  · subst b
    exact ⟨Classical.ofNonempty,by simp [probeMesh]; exact le_antisymm l u⟩
  obtain ⟨i,h⟩ := probeDial_surject (x := (x-a)/(b-a))
    (div_nonneg (by linarith) (by linarith))
    (div_le_one_of_le₀ (by linarith) (by linarith))
  exact ⟨i, by rw [probeMesh,h,div_mul_cancel₀ _ (sub_pos.mpr e).ne']; ring⟩

theorem Legal.max_interval (hf : Legal f) {a b : g.R} (h : a ≤ b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f y ≤ f x := by
  obtain ⟨i,t⟩ := Legal.exists_max (f := fun i => f (probeMesh a b i)) (by exact fun I => plot_fun fun J r x a_1 => Plot.app (hf J) (Plot.app (Plot.app (Plot.app (legal_probeMesh J) (legal_auto a J)) (legal_auto b J)) ‹Plot x›))
  refine ⟨_,(probeMesh_bounds h i).1,(probeMesh_bounds h i).2, fun y u v => ?_⟩
  obtain ⟨j,rfl⟩ := probeMesh_surject u v
  exact t j

set_option maxHeartbeats 4000000 in
/-- Small-tail threshold: if small at infinity and at an endpoint, small at
some finite point. -/
theorem Legal.cut (hf : Legal f) (h : ∀ x : g.R, 0 ≤ x → 1 ≺ x → f x ≺ 1)
    (e : ∃ b, 0 ≤ b ∧ f b ≤ 0) {r : g.R} (rp : 0 < r) (ra : 1 ≼ r) :
    ∃ x, 0 ≤ x ∧ x ≼ 1 ∧ f x ≤ r := by
  obtain ⟨b,bp,fb⟩ := e
  by_cases bl : b ≼ 1
  · exact ⟨_,bp,bl, fb.trans rp.le⟩
  by_contra! k
  let d := r / 2 / b
  have bn : b ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have q3 := @instIsStrictOrderedRingR g
                         have q4 := @Iff.mp _ (¬Tropic.Cmp { K := R g, field := instFieldR, order := instLinearOrderR, strict := q3 } (Tropic.Step.two { K := R g, field := instFieldR, order := instLinearOrderR, strict := q3 }) b
                           (Tropic.Step.one { K := R g, field := instFieldR, order := instLinearOrderR, strict := q3 })) (Iff.refl (¬Grow 2 b 1)) bl
                         have q5 := @Iff.mpr _ (¬Tropic.Good { K := R g, field := instFieldR, order := instLinearOrderR, strict := q3 } false false b) (Iff.refl (¬b = 0)) (Tropic.Step.cmp_z _ _ _ _ q4)
                         exact Classical.byContradiction (fun (q1 : ¬b ≠ 0) => q1 q5))
  have dp : 0 < d := by (set_option backward.isDefEq.respectTransparency false in
                         have q3 := @instIsStrictOrderedRingR g
                         let q4 : Tropic.Kit := { K := R g, field := instFieldR, order := instLinearOrderR, strict := q3 }
                         have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q6 := r / 2
                         have q7 := Tropic.Op.flipMul q4 r (Tropic.Op.inv q4 2) q6 (Tropic.Op.divRow q4 r 2)
                         have q8 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                         have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q6) fun h => r }) 0 q6 7 rfl rfl
                         have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q6) fun h => r }) 1 r 7 rfl rfl
                         have q11 := Tropic.Lin.rscale _ _ _ _ q9 _ _ q10 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q7 q8)
                         have q14 := @Iff.mp (0 < r) (¬Tropic.Good q4 true true r) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) r) rp
                         have q16 := fun (q2 : ¬Tropic.Promo q4 true r q6) => have q12 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (@Tropic.Lin.ofNotPromo q4 _ r _ q6 _ q9 q2) 2 :);
                           have q13 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true r _ q11) _ q12 :);
                           (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q6) fun h => r }) true r true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 r 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) 2)) q13 0
                              (@Tropic.checked q4 _ _ 7 rfl rfl) q14 :)
                         have q18 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q16)
                         have q21 := fun (q19 : Tropic.Good q4 false false r) => @Iff.mp (0 < r) (¬Tropic.Good q4 true true r) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) r) rp (Tropic.Step.of_zero q4 r true q19)
                         have q22 := Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q18 q21
                         let q24 := Tropic.Op.inv q4 b
                         have q26 := fun (q23 : Tropic.Good q4 false false q24) => @Iff.mp _ (¬Tropic.Good q4 false false b) (Iff.refl (¬b = 0)) bn (@Iff.mp _ _ (@Tropic.Step.inv_good q4 b q24 rfl _ _) q23)
                         have q34 := fun (q1 : ¬0 < d) => have q29 := (fun (q28 : ¬Tropic.Good q4 true true (q6 / b)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q28) :); have q32 := (fun (q17 : Tropic.Good q4 true false q6) =>
                           have q27 := (Tropic.Step.prod_sign q4 q6 q24 (q6 / b) (Tropic.Op.divRow q4 q6 b) false false q17 (@Iff.mpr _ _ (@Tropic.Step.inv_good q4 b q24 rfl _ _) bp) :); have q30 := (Tropic.Step.sign_zero _ _ q27
                           (Classical.byContradiction q29) :); (Tropic.Step.prod_nz _ q6 _ _ (Tropic.Op.divRow q4 q6 b) q22 q26 q30 :) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q16) (Tropic.Step.sign_cover _ _ q32) :)
                         exact Classical.byContradiction q34)
  have fee : d * b = r / 2 := div_mul_cancel₀ _ bn
  obtain ⟨x,xp,xb,m⟩ := Legal.max_interval (f:=fun x => min r (f x) + d*x)
    (by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (legal_add J) (Plot.app (Plot.app (legal_min J) (legal_auto r J)) (Plot.app (hf J) ‹Plot x›))) (Plot.app (Plot.app (legal_mul J) (legal_auto d J)) ‹Plot x›)) bp
  have u := k 0 le_rfl (by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            have q3 := @instIsStrictOrderedRingR g
                            let q4 : Tropic.Kit := { K := R g, field := instFieldR, order := instLinearOrderR, strict := q3 }
                            have q6 := fun (q1 : @Not (@Grow (R g) _ _ 2 0 1)) => Tropic.Step.cmp_z _ (Tropic.Step.two q4) (Tropic.Step.zero q4) (Tropic.Step.one q4) q1 rfl
                            exact Classical.byContradiction q6))
  have ux := m 0 le_rfl bp
  rw [min_eq_left u.le, mul_zero, add_zero] at ux
  have dx := mul_le_mul_of_nonneg_left xb dp.le
  have xl : x ≼ 1 := by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have q4 := @instIsStrictOrderedRingR g
                         let q5 : Tropic.Kit := { K := R g, field := instFieldR, order := instLinearOrderR, strict := q4 }
                         let q6 := Tropic.Step.two q5
                         let q9 := d * b
                         have q10 := Tropic.Op.flipMul q5 r (Tropic.Op.inv q5 2) (r / 2) (Tropic.Op.divRow q5 r 2)
                         have q11 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                         let q12 : (Tropic.Basis q5) := { base := 45, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => f x) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => r)) (Tropic.fork q5 3 (fun h => r / 2)
                                                            (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 q9 (r / 2)) fun h => q9))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 (f x) (min r (f x))) (Tropic.fork q5 7
                           (fun h => min r (f x)) fun h => d * x)) (Tropic.fork q5 9 (fun h => min r (f x) + d * x) (Tropic.fork q5 10 (fun h => Tropic.Op.sub q5 r (min r (f x) + d * x)) fun h => Tropic.Op.sub q5 (d * x) q9))) }
                         have q13 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q12 3 (r / 2) 45 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 r 45 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q10 q11)
                         have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 4 _ 45 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 (r / 2) 45 rfl rfl) q9 _
                           (@Tropic.spot_intro q5 q12 5 q9 45 rfl rfl) (@Tropic.Op.subRow q5 q9 _)) 2) _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 6 _ 45 rfl rfl) _ _
                           (@Tropic.spot_intro q5 q12 7 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 0 _ 45 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                         have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                         have q16 := Tropic.spot_intro q5 q12 7 (min r (f x)) 45 rfl rfl
                         have q17 := Tropic.spot_intro q5 q12 9 (min r (f x) + d * x) 45 rfl rfl
                         have q18 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q12 8 (d * x) 45 rfl rfl) _ _ q17 rfl
                         have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 10 _ 45 rfl rfl) _ _ q17 r _ (Tropic.spot_intro q5 q12 2 r 45 rfl rfl)
                           (@Tropic.Op.subRow q5 r _)) _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 11 _ 45 rfl rfl) q9 _ (@Tropic.spot_intro q5 q12 5 q9 45 rfl rfl) _ _ (Tropic.spot_intro q5 q12 8 (d * x) 45 rfl rfl)
                           (@Tropic.Op.subRow q5 _ q9)))
                         have q20 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q19)
                         have q22 := Tropic.spot_intro q5 q12 4 (Tropic.Op.sub q5 q9 (r / 2)) 45 rfl rfl
                         have q23 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q9 _) fee)
                         have q24 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q22 q23) 2
                         have q26 := Tropic.spot_intro q5 q12 6 (Tropic.Op.sub q5 (f x) (min r (f x))) 45 rfl rfl
                         have q27 := Tropic.Lin.ofGood _ _ true q9 false _ _ q26 (Tropic.Op.minY q5 r (f x))
                         have q28 := Tropic.spot_intro q5 q12 10 (Tropic.Op.sub q5 r (min r (f x) + d * x)) 45 rfl rfl
                         have q29 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 r (min r (f x) + d * x))) (Tropic.Op.leSub q5 r (min r (f x) + d * x)) ux
                         have q30 := Tropic.spot_intro q5 q12 11 (Tropic.Op.sub q5 (d * x) q9) 45 rfl rfl
                         have q31 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (d * x) q9)) (Tropic.Op.leSub q5 (d * x) q9) dx
                         have q32 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q28 q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11)))
                           (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q30 q31)
                         have q33 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 6)) q27 _ q32
                         let q37 := Tropic.Step.zero q5
                         have q39 := fun (q36 : Tropic.Good q5 false false d) => @Iff.mp (0 < d) (¬Tropic.Good q5 true true d) (Tropic.Op.ltNot q5 q37 d) dp (Tropic.Step.of_zero q5 d true q36)
                         have q40 := @Iff.mp _ (¬Tropic.Good q5 false false b) (Iff.refl (¬b = 0)) bn
                         have q43 := fun (q41 : ¬Tropic.Good q5 true false d) => @Iff.mp (0 < d) (¬Tropic.Good q5 true true d) (Tropic.Op.ltNot q5 q37 d) dp (Tropic.Step.sign_cover _ _ q41)
                         have q44 := Tropic.Step.prod_sign q5 d b q9 rfl false false (Classical.byContradiction q43) bp
                         have q46 := fun (q35 : Tropic.Good q5 true true q9) => Tropic.Step.prod_nz q5 d b q9 rfl q39 q40 (Tropic.Step.sign_zero _ _ q44 q35)
                         have q48 := fun (q8 : ¬Tropic.Promo q5 true q9 (f x)) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 (f x) 45 rfl rfl) q8 :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 45 0))) q21 _ q24 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q20 _ q25) _ q33 :);
                           (Tropic.Lin.finish q5 q12 true q9 true (Tropic.Pack.spot (Nat.pow 45 5)) (@Tropic.spot_intro q5 _ 5 q9 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 2)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10))
                              (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Pack.spot (Nat.pow 45 5)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))) 2)))
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11)))))) q34 0
                              (@Tropic.checked q5 q12 _ 45 rfl rfl) q46 :)
                         have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
                         have q50 := Tropic.Step.cmp_link _ q6 _ _ q49 (Tropic.Step.prod_nz q5 d b q9 rfl q39 q40)
                         have q51 := Tropic.spot_intro q5 q12 1 (Tropic.Step.one q5) 45 rfl rfl
                         have q54 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ q26 _ _ q16 _ _ (Tropic.spot_intro q5 q12 0 (f x) 45 rfl rfl) (@Tropic.Op.subRow q5 _ _))) 2
                         have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ q22 _ _ (Tropic.spot_intro q5 q12 3 (r / 2) 45 rfl rfl) q9 _ (@Tropic.spot_intro q5 q12 5 q9 45 rfl rfl)
                           (@Tropic.Op.subRow q5 q9 _)) 2) _ q54
                         have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q55
                         have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ q28 _ _ q17 r _ (Tropic.spot_intro q5 q12 2 r 45 rfl rfl) (@Tropic.Op.subRow q5 r _)) 2) _ (@Tropic.Lin.rzTimes q5 q12 _
                           (@Tropic.Lin.radd q5 q12 _ _ q30 q9 _ (@Tropic.spot_intro q5 q12 5 q9 45 rfl rfl) _ _ (Tropic.spot_intro q5 q12 8 (d * x) 45 rfl rfl) (@Tropic.Op.subRow q5 _ q9)) 2)
                         have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q12 _ q18 2) _ q57
                         have q59 := Tropic.Lin.ofZero _ _ true r _ (Tropic.Lin.rzPlus _ _ _ q56 _ q58)
                         have q62 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))) (@Tropic.Lin.ofGood q5 q12 _ r _ _ _ q22 q23) 2
                         have q64 := Tropic.Lin.ofGood _ _ true r false _ _ q26 (Tropic.Op.minY q5 r (f x))
                         have q65 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 6)) q64 2
                         have q66 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) (@Tropic.Lin.ofGood q5 q12 _ r _ _ _ q28 q29) 2
                         have q67 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))) (@Tropic.Lin.ofGood q5 q12 _ r _ _ _ q30 q31) 2
                         have q68 := Tropic.Lin.plus _ _ _ _ _ q65 _ (Tropic.Lin.plus _ _ _ _ _ q66 _ q67)
                         have q69 := @Iff.mp (0 < r) (¬Tropic.Good q5 true true r) (Tropic.Op.ltNot q5 q37 r) rp
                         have q71 := fun (q53 : ¬Tropic.Cmp q5 q6 r (f x)) => have q60 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 0 (f x) 45 rfl rfl) q53 :); have q61 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 45 0))) q60 2 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ q59 _ (Tropic.Lin.plus _ _ _ _ _ q61 _ q62) :);
                           (Tropic.Lin.finish q5 q12 true r true (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.spot_intro q5 q12 2 r 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 2)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 45 0))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 6)) 2) (Tropic.Pack.plus (Tropic.Pack.times
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q68) 0
                              (@Tropic.checked q5 q12 _ 45 rfl rfl) q69 :)
                         have q74 := fun (q72 : Tropic.Good q5 false false r) => @Iff.mp (0 < r) (¬Tropic.Good q5 true true r) (Tropic.Op.ltNot q5 q37 r) rp (Tropic.Step.of_zero q5 r true q72)
                         have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2 r 45 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 (f x) 45 rfl rfl) (Classical.byContradiction q71) q74 (Tropic.Mag.rootMark q5 q6)
                         have q77 := fun (q1 : ¬Grow 2 x 1) => have q3 := (Tropic.Op.impApp _ _ (h _ xp) (@Iff.mpr _ _ (@Iff.refl _) q1) :); have q7 := (@Iff.mp _ (¬Tropic.Cmp q5 q6 (Tropic.Step.one q5) (f x)) (Iff.refl (¬Grow 2 1
                           (f x))) q3 :); have q52 := (Tropic.Mag.weak _ _ _ q6 _ _ q51 _ _ (Tropic.spot_intro q5 q12 2 r 45 rfl rfl) ra (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.rootMark q5 q6) :);
                           have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 45 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 45 rfl rfl) q7 q50 _ (Tropic.Mag.plus _ _ _ _ q52 _ q75)
                           (@Tropic.checked q5 q12 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :)
                         exact Classical.byContradiction q77)
  have v := k (x+1) (by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @instIsStrictOrderedRingR g
                         let q3 : Tropic.Kit := { K := R g, field := instFieldR, order := instLinearOrderR, strict := q2 }
                         have q4 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => x) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h => x + 1) }) 0 x 7 rfl rfl
                         have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => x) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h => x + 1) }) 1 (Tropic.Step.one q3) 7 rfl rfl
                         have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => x) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h => x + 1) }) 2 (x + 1) 7 rfl rfl
                         have q7 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (@Eq.refl (R g) (x + 1))
                         have q8 := Tropic.Lin.ofZero _ _ true (Tropic.Step.one q3) _ (Tropic.Lin.rzNeg _ _ _ q7)
                         have q9 := Tropic.Lin.ofGood _ _ true (Tropic.Step.one q3) false _ _ q4 xp
                         have q13 := fun (q1 : ¬0 ≤ x + 1) => have q10 := (Tropic.Lin.ofGood _ _ true (Tropic.Step.one q3) true _ _ q6 (Tropic.Step.sign_cover q3 (x + 1) q1) :); have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                           (Nat.pow 7 0)) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q10 :);
                           (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q8 _ q11) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) (Tropic.Step.pos_one q3) :)
                         exact Classical.byContradiction q13)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                    let q3 := x + 1
                                                                    have q5 := @instIsStrictOrderedRingR g
                                                                    let q6 : Tropic.Kit := { K := R g, field := instFieldR, order := instLinearOrderR, strict := q5 }
                                                                    let q7 := Tropic.Step.one q6
                                                                    have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                                    let q11 := Tropic.Step.two q6
                                                                    have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => x) }) 2 x 7 rfl rfl
                                                                    have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => x) }) 0 q7 7 rfl rfl
                                                                    have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => x) }) 1 q3 7 rfl rfl
                                                                    have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (@Eq.refl (R g) q3)
                                                                    have q16 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                                                    have q23 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => x) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                                    have q25 := fun (q1 : ¬Grow 2 q3 1) => have q19 := (fun (q10 : ¬Tropic.Cmp q6 q11 q3 x) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0))
                                                                      (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q1) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q10) :);
                                                                      (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q16 _ q17) 0 (@Tropic.checked q6 _ _ 7 rfl rfl)
                                                                      (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :);
                                                                      have q21 := (Tropic.Mag.weak _ _ _ q11 _ _ q12 _ _ q13 xl q20 (Tropic.Mag.rootMark q6 q11) :); have q22 := (Tropic.Mag.plus _ _ _ _ q21 _
                                                                      (@Tropic.Mag.weak q6 _ q11 q11 q3 _ q14 x _ q12 (Classical.byContradiction q19) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) (Tropic.Mag.rootMark q6 q11)) :);
                                                                      have q24 := (Tropic.Mag.forceOut _ _ _ q11 _ _ q13 _ _ q14 q1 q9 _ q22 q23 :); (Tropic.Mag.finish _ _ q24 :)
                                                                    exact Classical.byContradiction q25))
  have vx := m (x+1) (by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @instIsStrictOrderedRingR g
                          let q3 : Tropic.Kit := { K := R g, field := instFieldR, order := instLinearOrderR, strict := q2 }
                          have q4 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => x) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h => x + 1) }) 0 x 7 rfl rfl
                          have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => x) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h => x + 1) }) 1 (Tropic.Step.one q3) 7 rfl rfl
                          have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => x) (Tropic.fork q3 1 (fun h => Tropic.Step.one q3) fun h => x + 1) }) 2 (x + 1) 7 rfl rfl
                          have q7 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (@Eq.refl (R g) (x + 1))
                          have q8 := Tropic.Lin.ofZero _ _ true (Tropic.Step.one q3) _ (Tropic.Lin.rzNeg _ _ _ q7)
                          have q9 := Tropic.Lin.ofGood _ _ true (Tropic.Step.one q3) false _ _ q4 xp
                          have q13 := fun (q1 : ¬0 ≤ x + 1) => have q10 := (Tropic.Lin.ofGood _ _ true (Tropic.Step.one q3) true _ _ q6 (Tropic.Step.sign_cover q3 (x + 1) q1) :); have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                            (Nat.pow 7 0)) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q10 :);
                            (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q8 _ q11) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) (Tropic.Step.pos_one q3) :)
                          exact Classical.byContradiction q13)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := x + 1
                                                                     have q4 := @instIsStrictOrderedRingR g
                                                                     let q5 : Tropic.Kit := { K := R g, field := instFieldR, order := instLinearOrderR, strict := q4 }
                                                                     let q6 := Tropic.Step.one q5
                                                                     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                     let q10 := Tropic.Step.two q5
                                                                     let q11 := Tropic.Op.sub q5 q2 b
                                                                     let q12 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => b) (Tropic.fork q5 2 (fun h => x) (Tropic.fork q5 3 (fun h =>
                                                                       q2) fun h => q11)) }
                                                                     have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 2 x 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q2 11 rfl rfl)
                                                                       (@Eq.refl (R g) q2)
                                                                     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 4 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 b 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q5 q12 3 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 b)
                                                                     have q15 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                                     have q16 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 0 q6 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) bl)
                                                                     have q17 := Tropic.Lin.plus q5 q12 true b (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
                                                                       (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) (Tropic.Lin.ofZero _ _ true b _ q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q16
                                                                     have q27 := fun (q25 : Tropic.Good q5 false false d) => @Iff.mp (0 < d) (¬Tropic.Good q5 true true d) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) d) dp
                                                                       (Tropic.Step.of_zero q5 d true q25)
                                                                     have q28 := @Iff.mp _ (¬Tropic.Good q5 false false b) (Iff.refl (¬b = 0)) bn
                                                                     have q31 := fun (q29 : ¬Tropic.Good q5 true false d) => @Iff.mp (0 < d) (¬Tropic.Good q5 true true d) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) d) dp
                                                                       (Tropic.Step.sign_cover _ _ q29)
                                                                     have q32 := Tropic.Step.prod_sign q5 d b (d * b) rfl false false (Classical.byContradiction q31) bp
                                                                     have q35 := fun (q24 : Tropic.Good q5 true true b) => have q33 := (Tropic.Step.prod_sign q5 d b (d * b) rfl false true (Classical.byContradiction q31) q24 :);
                                                                       (Tropic.Step.prod_nz q5 d b (d * b) rfl q27 q28 (Tropic.Step.sign_zero _ _ q32 q33) :)
                                                                     have q41 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                     have q42 := @Iff.mp _ (¬Tropic.Cmp q5 q10 b q6) (Iff.refl (¬Grow 2 b 1)) bl
                                                                     have q43 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                                     have q45 := fun (q1 : ¬q2 ≤ b) => have q21 := (fun (q19 : ¬Tropic.Good q5 true false q11) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 b)
                                                                       (@Tropic.Step.sign_cover q5 q11 q19)) :); have q22 := (Tropic.Lin.ofGood q5 q12 true b false q11 (Tropic.Pack.spot (Nat.pow 11 4))
                                                                       (Tropic.spot_intro q5 q12 4 q11 11 rfl rfl) (Classical.byContradiction q21) :); have q37 := (fun (q9 : ¬Tropic.Cmp q5 q10 b x) =>
                                                                       have q18 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 2 x 11 rfl rfl) q9 :); have q23 := (Tropic.Lin.plus q5 q12 true b (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 11 2))) q18 (Tropic.Pack.spot (Nat.pow 11 4)) q22 :); (Tropic.Lin.finish q5 q12 true b true (Tropic.Pack.spot (Nat.pow 11 1))
                                                                       (@Tropic.spot_intro q5 _ 1 b 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                                                       (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q23) 0
                                                                       (@Tropic.checked q5 q12 _ 11 rfl rfl) q35 :) :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q28 :);
                                                                       have q39 := (Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q12 2 x 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 11 rfl rfl) xl q38
                                                                       (Tropic.Mag.rootMark q5 q10) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 b 11 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 x 11 rfl rfl)
                                                                       (Classical.byContradiction q37) q28 (Tropic.Mag.rootMark q5 q10) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 11 rfl rfl) _ _
                                                                       (Tropic.spot_intro q5 q12 1 b 11 rfl rfl) q42 q8 _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) q43 :); (Tropic.Mag.finish _ _ q44 :)
                                                                     exact Classical.byContradiction q45))
  rw [min_eq_left v.le, mul_add, mul_one] at vx
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingR g
   let q3 : Tropic.Kit := { K := R g, field := instFieldR, order := instLinearOrderR, strict := q2 }
   let q4 := min r (f x) + d * x
   let q5 := r + (d * x + d)
   let q6 := Tropic.Op.sub q3 q5 q4
   let q7 : (Tropic.Basis q3) := { base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 r (min r (f x))) fun h => min r (f x)) (Tropic.fork q3 2 (fun h => r) fun h => d * x)) (Tropic.fork q3 5
     (Tropic.fork q3 4 (fun h => q4) fun h => d) (Tropic.fork q3 6 (fun h => d * x + d) (Tropic.fork q3 7 (fun h => q5) fun h => q6))) }
   have q8 := Tropic.spot_intro q3 q7 0 (Tropic.Op.sub q3 r (min r (f x))) 19 rfl rfl
   have q9 := Tropic.spot_intro q3 q7 1 (min r (f x)) 19 rfl rfl
   have q10 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ (Tropic.spot_intro q3 q7 2 r 19 rfl rfl) (Tropic.Op.subRow q3 r (min r (f x)))
   have q11 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q3 q7 3 (d * x) 19 rfl rfl) _ _ (Tropic.spot_intro q3 q7 4 q4 19 rfl rfl) rfl
   have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q11
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q7 8 q6 19 rfl rfl) _ _ (Tropic.spot_intro q3 q7 4 q4 19 rfl rfl) _ _ (Tropic.spot_intro q3 q7 7 q5 19 rfl rfl) (Tropic.Op.subRow q3 q5 q4)
   have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 r _ (Tropic.spot_intro q3 q7 2 r 19 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 6 _ 19 rfl rfl) q5 _ (@Tropic.spot_intro q3 q7 7 q5 19 rfl rfl) rfl)) _ q13
   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 _ _ (Tropic.spot_intro q3 q7 3 (d * x) 19 rfl rfl) d _ (@Tropic.spot_intro q3 q7 5 d 19 rfl rfl) _ _
     (@Tropic.spot_intro q3 q7 6 _ 19 rfl rfl) rfl)) _ q14
   have q16 := Tropic.Lin.ofZero _ _ true d _ (Tropic.Lin.rzPlus _ _ _ q12 _ q15)
   have q17 := Tropic.Lin.ofGood _ _ true d false _ _ q8 (Tropic.Op.minX q3 r (f x))
   have q18 := @Iff.mp _ (Tropic.Good q3 true true q6) (Tropic.Op.leSub q3 q5 q4) vx
   have q19 := Tropic.Lin.ofGood _ _ _ d _ _ _ (Tropic.spot_intro q3 q7 8 q6 19 rfl rfl) q18
   have q20 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q19
   have q21 := @Iff.mp (0 < d) (¬Tropic.Good q3 true true d) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) d) dp
   have q22 := Tropic.checked q3 q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot
     (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 5))) 1))) 19 rfl rfl
   have q23 := Tropic.Lin.finish q3 q7 true d true (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q3 q7 5 d 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 8))))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q20) 0 q22 q21
   exact Classical.byContradiction (fun (q1 : ¬False) => q23))

end OAI.NumberTheory.RankCircuits.NSA
